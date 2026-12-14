import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.SelbergStripCore

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Selberg Upper Bound on the Strip `[X^(1/2 - delta), sqrt X]`

Combines `SelbergStripCore` (`selberg_quadratic_form_eq_inv`, `selbergSumG_lower`),
Chebyshev Abel summation, `primeCountAP_grh_bound` (for `boxMainTerm_lower`), and
`boxPrimeCount_typeI_extended` to prove `strip_upper_bound`.
-/

section StripPrimeSumAndMainTerm

/-- Harmonic upper bound on `[A, B]` for `A >= 2`: `sum_{n=A}^B 1/n <= 1/A + log B - log A`. -/
lemma sum_inv_Icc_le_log_diff {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    (∑ n ∈ Finset.Icc A B, (1 : ℝ) / (n : ℝ)) ≤
    1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast] at hlog ⊢
    have hdiv : ((n : ℝ) - 1) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have htail : ∀ k : ℕ,
      (∑ n ∈ Finset.Icc (A + 1) (A + k), (1 : ℝ) / (n : ℝ)) ≤
      Real.log ((A + k : ℕ) : ℝ) - Real.log (A : ℝ) := by
    intro k
    induction k with
    | zero =>
      have hemp : Finset.Icc (A + 1) (A + 0) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]; simp
    | succ m ih =>
      have hsp : Finset.Icc (A + 1) (A + (m + 1)) =
          insert (A + m + 1) (Finset.Icc (A + 1) (A + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hs := hstep (A + m + 1) (by omega)
      have hsub : A + m + 1 - 1 = A + m := by omega
      rw [hsub] at hs
      have hadd : A + (m + 1) = A + m + 1 := by omega
      rw [hadd]
      linarith
  have hsplit : Finset.Icc A B = insert A (Finset.Icc (A + 1) B) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hB_eq : B = A + (B - A) := by omega
  have ht := htail (B - A)
  rw [← hB_eq] at ht
  linarith

/-- Chebyshev Abel-summation upper bound on `sum_{p in [A, B]} rho(p) / p`. -/
lemma strip_rho_div_p_le {A B : ℕ} (hA : 4 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤
    12 / Real.log (A : ℝ) +
      (12 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) := by
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  -- Step 1: `rho p <= 2` on primes
  have hrho2 : (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤
      2 * ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hle : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hpr
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
    calc (rho p : ℝ) / (p : ℝ) ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right hle hp_nn
      _ = 2 * (1 / (p : ℝ)) := by ring
  -- Step 2: Abel summation for `sum_{p in [A, B]} 1 / p`
  set piC : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter Nat.Prime).card
  have hpiC_le : ∀ n : ℕ, 2 ≤ n → (piC n : ℝ) ≤ 6 * (n : ℝ) / Real.log (n : ℝ) := by
    intro n hn
    have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hpI).2; omega), hpr⟩
    have hcard_le : piC n ≤ Nat.primeCounting n := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      exact Finset.card_le_card hsub
    exact (by exact_mod_cast hcard_le : (piC n : ℝ) ≤ (Nat.primeCounting n : ℝ)).trans
      (chebyshev_primeCounting_upper hn)
  have hdiff_piC : ∀ n : ℕ, 1 ≤ n →
      (if Nat.Prime n then (1 : ℝ) else 0) = (piC n : ℝ) - (piC (n - 1) : ℝ) := by
    intro n hn
    have hsp : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    dsimp only [piC]
    rw [hsp, Finset.filter_insert]
    by_cases hpr : Nat.Prime n
    · simp only [hpr, ↓reduceIte,
        Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
      push_cast; ring
    · simp only [hpr, ↓reduceIte]; ring
  have hsum_eq : (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ n ∈ Finset.Icc A B, ((piC n : ℝ) - (piC (n - 1) : ℝ)) * (1 / (n : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [← hdiff_piC n hn1]
    split_ifs <;> ring
  -- Abel summation identity by induction on `k = B - A`
  have habel : ∀ k : ℕ,
      (∑ n ∈ Finset.Icc A (A + k), ((piC n : ℝ) - (piC (n - 1) : ℝ)) * (1 / (n : ℝ))) =
      (piC (A + k) : ℝ) / ((A + k : ℕ) : ℝ) - (piC (A - 1) : ℝ) / (A : ℝ) +
      ∑ n ∈ Finset.Icc A (A + k - 1),
        (piC n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      have hemp : Finset.Icc A (A + 0 - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      ring
    | succ m ih =>
      have hsp1 : Finset.Icc A (A + (m + 1)) = insert (A + m + 1) (Finset.Icc A (A + m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsp2 : Finset.Icc A (A + (m + 1) - 1) = insert (A + m) (Finset.Icc A (A + m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        hsp2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hsub1 : A + m + 1 - 1 = A + m := by omega
      have hadd1 : A + (m + 1) = A + m + 1 := by omega
      rw [hsub1, hadd1]
      ring
  have hB_eq : B = A + (B - A) := by omega
  have hsum_abel : (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (piC B : ℝ) / (B : ℝ) - (piC (A - 1) : ℝ) / (A : ℝ) +
      ∑ n ∈ Finset.Icc A (B - 1),
        (piC n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    rw [hsum_eq, hB_eq]; exact habel (B - A)
  have hterm1 : (piC B : ℝ) / (B : ℝ) ≤ 6 / Real.log (A : ℝ) := by
    have hpiB := hpiC_le B (by omega)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hlogB_ge : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB)
    calc (piC B : ℝ) / (B : ℝ) ≤ (6 * (B : ℝ) / Real.log (B : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right hpiB hB_pos.le
      _ = 6 / Real.log (B : ℝ) := by field_simp [hB_pos.ne']
      _ ≤ 6 / Real.log (A : ℝ) := by
          rw [div_le_div_iff₀ (lt_of_lt_of_le hlogA_pos hlogB_ge) hlogA_pos]; linarith
  have hterm2 : (∑ n ∈ Finset.Icc A (B - 1),
        (piC n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) ≤
      (6 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) := by
    have hpt : ∀ n ∈ Finset.Icc A (B - 1),
        (piC n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
        (6 / Real.log (A : ℝ)) * (1 / (n : ℝ)) := by
      intro n hn
      have hnA : A ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn_ge : Real.log (A : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hnA)
      have hpi_n : (piC n : ℝ) ≤ 6 * (n : ℝ) / Real.log (A : ℝ) := by
        calc (piC n : ℝ) ≤ 6 * (n : ℝ) / Real.log (n : ℝ) := hpiC_le n (by omega)
          _ ≤ 6 * (n : ℝ) / Real.log (A : ℝ) := by
              rw [div_le_div_iff₀ (lt_of_lt_of_le hlogA_pos hlogn_ge) hlogA_pos]
              nlinarith
      have hdiff_le : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
        push_cast
        have h1 : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_succ n)
      calc (piC n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
          ≤ (6 * (n : ℝ) / Real.log (A : ℝ)) * (1 / (n : ℝ) ^ 2) :=
            mul_le_mul hpi_n hdiff_le hdiff_nn (by positivity)
        _ = (6 / Real.log (A : ℝ)) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
    have hsub_icc : Finset.Icc A (B - 1) ⊆ Finset.Icc A B :=
      Finset.Icc_subset_Icc le_rfl (Nat.sub_le B 1)
    calc (∑ n ∈ Finset.Icc A (B - 1), (piC n : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
        ≤ ∑ n ∈ Finset.Icc A (B - 1), (6 / Real.log (A : ℝ)) * (1 / (n : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (6 / Real.log (A : ℝ)) * ∑ n ∈ Finset.Icc A (B - 1), (1 : ℝ) / (n : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (6 / Real.log (A : ℝ)) * ∑ n ∈ Finset.Icc A B, (1 : ℝ) / (n : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ (6 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_diff (by omega) hAB) (by positivity)
  have hneg_nn : 0 ≤ (piC (A - 1) : ℝ) / (A : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1p : (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      6 / Real.log (A : ℝ) +
      (6 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) := by
    linarith
  calc (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (rho p : ℝ) / (p : ℝ))
      ≤ 2 * ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := hrho2
    _ ≤ 2 * (6 / Real.log (A : ℝ) +
          (6 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ))) := by linarith
    _ = 12 / Real.log (A : ℝ) +
          (12 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) := by ring

/-- Exact telescoping formula for `liMain`: `liMain N = 2 / log 2 + sum_{n=2}^{N-1} 1 / log(n+1)`. -/
lemma liMain_eq_sum_inv_log {N : ℕ} (hN : 2 ≤ N) :
    liMain N = 2 / Real.log 2 + ∑ n ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have hm1 : m = 1 := by omega
      subst hm1
      unfold liMain
      have hemp : Finset.Icc 2 (1 + 1 - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp only [show ¬ (1 + 1 < 2) by omega, ↓reduceIte, hemp, Finset.sum_empty]
      norm_num
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      unfold liMain at hih ⊢
      simp only [show ¬ (m < 2) by omega, ↓reduceIte] at hih
      simp only [show ¬ (m + 1 < 2) by omega, ↓reduceIte]
      have hsp : Finset.Icc 2 (m + 1 - 1) = insert m (Finset.Icc 2 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hstep : ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) +
          (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
          (m : ℝ) / Real.log (m : ℝ) + 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
        push_cast; ring
      linarith

/-- Difference lower bound for `liMain`: `liMain N - liMain M >= (N - M) / log N` for `2 <= M <= N`. -/
lemma liMain_sub_ge {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    ((N - M : ℕ) : ℝ) / Real.log (N : ℝ) ≤ liMain N - liMain M := by
  rw [liMain_eq_sum_inv_log (hM.trans hMN), liMain_eq_sum_inv_log hM]
  have hsub_icc : Finset.Icc 2 (M - 1) ⊆ Finset.Icc 2 (N - 1) :=
    Finset.Icc_subset_Icc le_rfl (by omega)
  have hsdiff : Finset.Icc 2 (N - 1) \ Finset.Icc 2 (M - 1) = Finset.Icc M (N - 1) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hdiff_eq :
      (2 / Real.log 2 + ∑ n ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) -
      (2 / Real.log 2 + ∑ n ∈ Finset.Icc 2 (M - 1), (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Icc M (N - 1), (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [← hsdiff, ← Finset.sum_sdiff hsub_icc]; ring
  rw [hdiff_eq]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  calc ((N - M : ℕ) : ℝ) / Real.log (N : ℝ)
      = ∑ _n ∈ Finset.Icc M (N - 1), (1 : ℝ) / Real.log (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : N - 1 + 1 - M = N - M := by omega
        rw [hcard, nsmul_eq_mul]; ring
    _ ≤ ∑ n ∈ Finset.Icc M (N - 1), (1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro n hn
        have hn1 : 1 < n + 1 := by have := (Finset.mem_Icc.mp hn).1; omega
        have hnN : n + 1 ≤ N := by have := (Finset.mem_Icc.mp hn).2; omega
        have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hn1)
        exact one_div_le_one_div_of_le hlog_pos
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))

/-- Lower bound on `boxMainTerm X`: `boxMainTerm X >= X^(3/4) / (128 * log X)` for large `X`. -/
theorem boxMainTerm_lower :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) ≤ boxMainTerm X := by
  rcases primeCountAP_grh_bound with ⟨C_pi, hC_pos, hgrh⟩
  -- For large X, X^(7/128) dominates 32 * C_pi * log X
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      32 * C_pi * Real.log x ≤ x ^ ((7 : ℝ) / 128) ∧
      (100000 : ℝ) ≤ x ∧
      (16 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 32 * C_pi * Real.log x ≤ x ^ ((7 : ℝ) / 128) := by
      have hlim := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (7 : ℝ) / 128)
      have hbd := hlim.bound (by positivity : (0 : ℝ) < 1 / (32 * C_pi))
      filter_upwards [hbd, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      have hpow_nn : 0 ≤ x ^ ((7 : ℝ) / 128) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hpow_nn] at hx
      have hmul := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 32 * C_pi)
      have hcancel : 32 * C_pi * (1 / (32 * C_pi) * x ^ ((7 : ℝ) / 128)) = x ^ ((7 : ℝ) / 128) := by
        field_simp [hC_pos.ne']
      linarith
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (100000 : ℝ) ≤ x := Filter.eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, (16 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      filter_upwards [Filter.eventually_ge_atTop ((16 : ℝ) ^ (4 : ℕ))] with x hx
      calc (16 : ℝ) = ((16 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
    exact h1.and (h2.and h3)
  rcases Filter.eventually_atTop.mp hev with ⟨R₀, hR₀⟩
  refine ⟨max 100000 (Nat.ceil R₀), le_max_left _ _, fun X hX => ?_⟩
  have hXR : R₀ ≤ (X : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  rcases hR₀ (X : ℝ) hXR with ⟨hdom, hX100k, hX14_ge16⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  set N := boxP2 X
  set M := boxP1 X - 1
  have hfl_ge16 : 16 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by
    exact_mod_cast Nat.le_floor hX14_ge16
  have hM_ge2 : 2 ≤ M := by
    dsimp only [M, boxP1]; omega
  have hMN : M ≤ N := by
    dsimp only [M, N, boxP1, boxP2]; omega
  have hN_le_X14 : (N : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [N, boxP2]
    have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) :=
      Nat.div_le_self _ 2
    exact (by exact_mod_cast h1 : (N : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg hX_pos.le _))
  have hN_le_X : (N : ℝ) ≤ (X : ℝ) := by
    calc (N : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := hN_le_X14
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  -- Exact relation `(boxPrimes X).card = primeCountAP 1 0 N - primeCountAP 1 0 M`
  have hcard_eq : ((boxPrimes X).card : ℝ) =
      (primeCountAP 1 0 (N : ℝ) : ℝ) - (primeCountAP 1 0 (M : ℝ) : ℝ) := by
    have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
    have hflM : Nat.floor (M : ℝ) = M := Nat.floor_natCast M
    have hS1 : (Finset.Icc 1 M).filter (fun p => Nat.Prime p ∧ p % 1 = 0 % 1) ⊆
        (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 1 = 0 % 1) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hMN)
    have hdiff_set :
        ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 1 = 0 % 1)) \
        ((Finset.Icc 1 M).filter (fun p => Nat.Prime p ∧ p % 1 = 0 % 1)) = boxPrimes X := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, mem_boxPrimes_iff,
        Nat.mod_one, and_true]
      have hP1_pos : 1 ≤ boxP1 X := by dsimp only [boxP1]; omega
      constructor
      · rintro ⟨⟨⟨_, hpN⟩, hpr⟩, hnot⟩
        refine ⟨⟨?_, hpN⟩, hpr⟩
        by_contra hlt
        exact hnot ⟨⟨by have := hpr.two_le; omega, by dsimp only [M]; omega⟩, hpr⟩
      · rintro ⟨⟨hp1, hpN⟩, hpr⟩
        exact ⟨⟨⟨by omega, hpN⟩, hpr⟩, fun ⟨⟨_, hpM⟩, _⟩ => by dsimp only [M] at hpM; omega⟩
    have hnat : (boxPrimes X).card + primeCountAP 1 0 (M : ℝ) = primeCountAP 1 0 (N : ℝ) := by
      unfold primeCountAP
      rw [hflN, hflM, ← hdiff_set]
      exact Finset.card_sdiff_add_card_eq_card hS1
    have hcast : ((boxPrimes X).card : ℝ) + (primeCountAP 1 0 (M : ℝ) : ℝ) =
        (primeCountAP 1 0 (N : ℝ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hgrhN := hgrh 1 0 N le_rfl (Nat.coprime_one_right 0) (by omega)
  have hgrhM := hgrh 1 0 M le_rfl (Nat.coprime_one_right 0) hM_ge2
  simp only [Nat.totient_one, Nat.cast_one, div_one, Real.log_one, zero_add, mul_one] at hgrhN hgrhM
  have hli_diff : (X : ℝ) ^ ((1 : ℝ) / 4) / (8 * Real.log (X : ℝ)) ≤ liMain N - liMain M := by
    have hNM_nat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 ≤ N - M := by
      dsimp only [N, M, boxP2, boxP1]; omega
    have hNM_real : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((N - M : ℕ) : ℝ) := by
      have hfl_gt : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hdiv4 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) - 3) / 4 ≤
          ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
        have hnat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤
            4 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4) + 3 := by omega
        have hcast : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤
            4 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
        linarith
      have hle_NM : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
        exact_mod_cast hNM_nat
      linarith
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le_X
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc (X : ℝ) ^ ((1 : ℝ) / 4) / (8 * Real.log (X : ℝ))
        = ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) / Real.log (X : ℝ) := by ring
      _ ≤ ((N - M : ℕ) : ℝ) / Real.log (X : ℝ) := div_le_div_of_nonneg_right hNM_real hlogX_pos.le
      _ ≤ ((N - M : ℕ) : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogN_pos hlogN_le
      _ ≤ liMain N - liMain M := liMain_sub_ge hM_ge2 hMN
  have herr_le : C_pi * (N : ℝ) ^ ((25 : ℝ) / 32) + C_pi * (M : ℝ) ^ ((25 : ℝ) / 32) ≤
      (X : ℝ) ^ ((1 : ℝ) / 4) / (16 * Real.log (X : ℝ)) := by
    have hM_le_N : (M : ℝ) ^ ((25 : ℝ) / 32) ≤ (N : ℝ) ^ ((25 : ℝ) / 32) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMN) (by norm_num)
    have hN_pow : (N : ℝ) ^ ((25 : ℝ) / 32) ≤ (X : ℝ) ^ ((25 : ℝ) / 128) := by
      calc (N : ℝ) ^ ((25 : ℝ) / 32)
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((25 : ℝ) / 32) :=
            Real.rpow_le_rpow (by positivity) hN_le_X14 (by norm_num)
        _ = (X : ℝ) ^ ((25 : ℝ) / 128) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
    have hmul_dom : 32 * C_pi * Real.log (X : ℝ) * (X : ℝ) ^ ((25 : ℝ) / 128) ≤
        (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow_add : (X : ℝ) ^ ((7 : ℝ) / 128) * (X : ℝ) ^ ((25 : ℝ) / 128) =
          (X : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc 32 * C_pi * Real.log (X : ℝ) * (X : ℝ) ^ ((25 : ℝ) / 128)
          ≤ (X : ℝ) ^ ((7 : ℝ) / 128) * (X : ℝ) ^ ((25 : ℝ) / 128) :=
            mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ ((1 : ℝ) / 4) := hpow_add
    have h2C : 2 * C_pi * (X : ℝ) ^ ((25 : ℝ) / 128) ≤
        (X : ℝ) ^ ((1 : ℝ) / 4) / (16 * Real.log (X : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    nlinarith
  have hbp_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / (16 * Real.log (X : ℝ)) ≤ ((boxPrimes X).card : ℝ) := by
    rw [hcard_eq]
    have h1 := (abs_le.mp hgrhN).1
    have h2 := (abs_le.mp hgrhM).2
    have hhalf : (X : ℝ) ^ ((1 : ℝ) / 4) / (8 * Real.log (X : ℝ)) -
        (X : ℝ) ^ ((1 : ℝ) / 4) / (16 * Real.log (X : ℝ)) =
        (X : ℝ) ^ ((1 : ℝ) / 4) / (16 * Real.log (X : ℝ)) := by ring
    linarith
  have hK_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (boxK X : ℝ) := by
    dsimp only [boxK]
    have hsqrt_ge : 16 ≤ Nat.sqrt X := by rw [Nat.le_sqrt]; omega
    have hlt : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := by
      have : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt X
      exact_mod_cast this
    have hX12_le : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (Nat.sqrt X : ℝ) + 1 := by
      have hsq_eq : (X : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow _).symm
      rw [hsq_eq]
      exact (Real.sqrt_le_sqrt hlt.le).trans
        (by rw [Real.sqrt_sq (by positivity)]; push_cast; rfl)
    have hdiv4 : ((Nat.sqrt X : ℝ) - 3) / 4 ≤ ((Nat.sqrt X / 4 : ℕ) : ℝ) := by
      have hnat : Nat.sqrt X ≤ 4 * (Nat.sqrt X / 4) + 3 := by omega
      have hcast : (Nat.sqrt X : ℝ) ≤ 4 * ((Nat.sqrt X / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
      linarith
    have hs16 : (16 : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast hsqrt_ge
    linarith
  unfold boxMainTerm
  have hprod_eq : ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) * ((X : ℝ) ^ ((1 : ℝ) / 4) / (16 * Real.log (X : ℝ))) =
      (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) := by
    have hadd : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) * ((X : ℝ) ^ ((1 : ℝ) / 4) / (16 * Real.log (X : ℝ)))
        = ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) / (128 * Real.log (X : ℝ)) := by ring
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) := by rw [hadd]
  rw [← hprod_eq]
  exact mul_le_mul hK_ge hbp_ge (by positivity) (by positivity)

end StripPrimeSumAndMainTerm

section StripUpperBoundTheorem

/-- Pointwise Selberg upper bound and Main + Error decomposition on a prime strip `[A, B]`. -/
lemma strip_selberg_split {X D_s A B : ℕ} (hDs_pos : 1 ≤ D_s) (hDs_lt_A : D_s < A) :
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime,
      ∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ)) ≤
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, ((rho p : ℝ) / (p : ℝ))) *
      boxMainTerm X * (1 / selbergSumG D_s) +
    ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
      ∑ p ∈ (Finset.Icc A B).filter Nat.Prime,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n),
          boxPrimeCount X n : ℕ) : ℝ) -
          ((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * boxMainTerm X| := by
  set P_strip := (Finset.Icc A B).filter Nat.Prime
  -- Step 1: Pointwise Selberg upper bound for each `p in P_strip`
  have hper_p : ∀ p ∈ P_strip,
      (∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ)) ≤
      ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        selbergLam D_s d₁ * selbergLam D_s d₂ *
          ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n),
            boxPrimeCount X n : ℕ) : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
    have hcop_pd : ∀ d ∈ selbergSupport D_s, Nat.Coprime p d := by
      intro d hd
      have hd_le : d ≤ D_s := (mem_selbergSupport_iff.mp hd).2.1
      have hd_pos : 1 ≤ d := (mem_selbergSupport_iff.mp hd).1
      exact hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
        have := Nat.le_of_dvd (by omega) hdvd; omega)
    -- Pointwise: for `m in roughSet (X/p) p`, `(sum_{d in S, d | m} lam_d)^2 = 1`
    have hrough_sq : ∀ m ∈ roughSet (X / p) p,
        (boxPrimeCount X (p * m) : ℝ) =
        (boxPrimeCount X (p * m) : ℝ) *
          (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ m), selbergLam D_s d) ^ 2 := by
      intro m hm
      rcases mem_roughSet_iff.mp hm with ⟨_, hno_small⟩
      have hfilt_one : (selbergSupport D_s).filter (fun d => d ∣ m) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdS, hdm⟩
          have hd_m := mem_selbergSupport_iff.mp hdS
          by_contra hd_ne1
          have hgt1 : 1 < d := by omega
          have hq_pr : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
          have hq_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
          have hq_le : d.minFac ≤ d := Nat.le_of_dvd (by omega) hq_dvd_d
          exact hno_small d.minFac hq_pr (by omega) (dvd_trans hq_dvd_d hdm)
        · rintro rfl
          exact ⟨one_mem_selbergSupport (by omega), one_dvd m⟩
      rw [hfilt_one, Finset.sum_singleton, selbergLam_one (by omega), one_pow, mul_one]
    -- Embed `m in roughSet (X/p) p` into `n = p * m in (Icc 2 X).filter (p | ·)`
    set Np := (Finset.Icc 2 X).filter (fun n => p ∣ n)
    have h1 : (∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ)) ≤
        ∑ n ∈ Np, (boxPrimeCount X n : ℝ) *
          (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2 := by
      have heq_m : (∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ)) =
          ∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ) *
            (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ m), selbergLam D_s d) ^ 2 :=
        Finset.sum_congr rfl hrough_sq
      rw [heq_m]
      have hinj : Set.InjOn (fun m => p * m) (↑(roughSet (X / p) p) : Set ℕ) := by
        intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp_pr.pos h
      have hsub : (roughSet (X / p) p).image (fun m => p * m) ⊆ Np := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        rcases mem_roughSet_iff.mp hm with ⟨hmI, _⟩
        rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmXp⟩
        have hpm_le : p * m ≤ X := (Nat.mul_le_mul_left p hmXp).trans (Nat.mul_div_le X p)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp_pr.two_le], hpm_le⟩, dvd_mul_right p m⟩
      have himg : (∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ) *
            (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ m), selbergLam D_s d) ^ 2) =
          ∑ n ∈ (roughSet (X / p) p).image (fun m => p * m), (boxPrimeCount X n : ℝ) *
            (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2 := by
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        apply Finset.sum_congr rfl; intro m _
        rw [Nat.mul_div_cancel_left m hp_pr.pos]
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    -- Expand the square and swap sums
    have h2 : (∑ n ∈ Np, (boxPrimeCount X n : ℝ) *
          (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2) =
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n),
              boxPrimeCount X n : ℕ) : ℝ) := by
      have hexp : ∀ n ∈ Np,
          (boxPrimeCount X n : ℝ) *
            (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2 =
          ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            if d₁ ∣ n / p ∧ d₂ ∣ n / p then
              selbergLam D_s d₁ * selbergLam D_s d₂ * (boxPrimeCount X n : ℝ)
            else 0 := by
        intro n _
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d₁ _
        by_cases h1d : d₁ ∣ n / p
        · simp only [h1d, true_and, ↓reduceIte]
          apply Finset.sum_congr rfl; intro d₂ _
          by_cases h2d : d₂ ∣ n / p
          · simp only [h2d, ↓reduceIte]; ring
          · simp [h2d]
        · simp [h1d]
      rw [Finset.sum_congr rfl hexp]
      -- Swap `∑ n` past `∑ d₁` and `∑ d₂`
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₁ hd₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₂ hd₂
      rw [Nat.cast_sum, Finset.mul_sum]
      have hfilt_eq : Np.filter (fun n => d₁ ∣ n / p ∧ d₂ ∣ n / p) =
          (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n) := by
        ext n
        simp only [Np, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hnI, hpn⟩, h1d, h2d⟩
          refine ⟨hnI, ?_⟩
          have hlcm : Nat.lcm d₁ d₂ ∣ n / p := Nat.lcm_dvd h1d h2d
          rcases hlcm with ⟨k, hk⟩
          exact ⟨k, by rw [← Nat.mul_div_cancel' hpn, hk]; ring⟩
        · rintro ⟨hnI, hmul⟩
          rcases hmul with ⟨k, hk⟩
          have hpn : p ∣ n := ⟨Nat.lcm d₁ d₂ * k, by rw [hk]; ring⟩
          have hdiv : n / p = Nat.lcm d₁ d₂ * k := by
            rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp_pr.pos]
          refine ⟨⟨hnI, hpn⟩, ?_, ?_⟩
          · rw [hdiv]; exact dvd_trans (Nat.dvd_lcm_left d₁ d₂) (dvd_mul_right _ k)
          · rw [hdiv]; exact dvd_trans (Nat.dvd_lcm_right d₁ d₂) (dvd_mul_right _ k)
      rw [← Finset.sum_filter, hfilt_eq]
    exact h1.trans h2.le
  -- Step 2: Sum over `p in P_strip` and decompose into Main Term + Error Term
  set E : ℕ → ℝ := fun q =>
    |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
      ((rho q : ℝ) / (q : ℝ)) * boxMainTerm X|
  have htotal_split :
      (∑ p ∈ P_strip, ∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ)) ≤
      (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * boxMainTerm X * (1 / selbergSumG D_s) +
      ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂) := by
    have hsum1 := Finset.sum_le_sum hper_p
    -- Decompose each term into main + remainder
    have hdecomp :
        (∑ p ∈ P_strip, ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n),
              boxPrimeCount X n : ℕ) : ℝ)) ≤
        (∑ p ∈ P_strip, ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * boxMainTerm X)) +
        ∑ p ∈ P_strip, ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          E (p * Nat.lcm d₁ d₂) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro p _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro d₁ hd₁
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro d₂ hd₂
      set M_val := ((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * boxMainTerm X
      set S_val := ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n),
        boxPrimeCount X n : ℕ) : ℝ)
      have hlam_le : |selbergLam D_s d₁ * selbergLam D_s d₂| ≤ 1 := by
        rw [abs_mul]
        calc |selbergLam D_s d₁| * |selbergLam D_s d₂|
            ≤ 1 * 1 := mul_le_mul (abs_selbergLam_le_one (by omega) hd₁)
              (abs_selbergLam_le_one (by omega) hd₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hdiff_le : selbergLam D_s d₁ * selbergLam D_s d₂ * (S_val - M_val) ≤ |S_val - M_val| := by
        calc selbergLam D_s d₁ * selbergLam D_s d₂ * (S_val - M_val)
            ≤ |selbergLam D_s d₁ * selbergLam D_s d₂ * (S_val - M_val)| := le_abs_self _
          _ = |selbergLam D_s d₁ * selbergLam D_s d₂| * |S_val - M_val| := abs_mul _ _
          _ ≤ 1 * |S_val - M_val| := mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
          _ = |S_val - M_val| := one_mul _
      dsimp only [E]
      linarith
    -- Evaluate Main Term via `selberg_quadratic_form_eq_inv`
    have hmain_eval :
        (∑ p ∈ P_strip, ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * boxMainTerm X)) =
        (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * boxMainTerm X * (1 / selbergSumG D_s) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
      have hpA : A ≤ p := (Finset.mem_Icc.mp hpI).1
      have hfac : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * boxMainTerm X) =
          (((rho p : ℝ) / (p : ℝ)) * boxMainTerm X) *
            (selbergLam D_s d₁ * selbergLam D_s d₂ * selbergH (Nat.lcm d₁ d₂)) := by
        intro d₁ hd₁ d₂ hd₂
        have hd1_le : d₁ ≤ D_s := (mem_selbergSupport_iff.mp hd₁).2.1
        have hd2_le : d₂ ≤ D_s := (mem_selbergSupport_iff.mp hd₂).2.1
        have hd1_pos : 1 ≤ d₁ := (mem_selbergSupport_iff.mp hd₁).1
        have hd2_pos : 1 ≤ d₂ := (mem_selbergSupport_iff.mp hd₂).1
        have hcop1 : Nat.Coprime p d₁ := hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd; omega)
        have hcop2 : Nat.Coprime p d₂ := hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd; omega)
        have hcop_lcm : Nat.Coprime p (Nat.lcm d₁ d₂) := by
          rw [hp_pr.coprime_iff_not_dvd]
          intro hdvd
          have hlcm_dvd_mul : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd_mul d₁ d₂
          have hpmul : p ∣ d₁ * d₂ := dvd_trans hdvd hlcm_dvd_mul
          rcases hp_pr.dvd_mul.mp hpmul with h1 | h2
          · exact (hp_pr.coprime_iff_not_dvd.mp hcop1) h1
          · exact (hp_pr.coprime_iff_not_dvd.mp hcop2) h2
        rw [rho_mul_of_coprime hcop_lcm]
        unfold selbergH
        push_cast; ring
      have hsum_d :
          (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            selbergLam D_s d₁ * selbergLam D_s d₂ *
              (((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * boxMainTerm X)) =
          (((rho p : ℝ) / (p : ℝ)) * boxMainTerm X) *
            (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
              selbergLam D_s d₁ * selbergLam D_s d₂ * selbergH (Nat.lcm d₁ d₂)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d₁ hd₁
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun d₂ hd₂ => hfac d₁ hd₁ d₂ hd₂)
      rw [hsum_d, selberg_quadratic_form_eq_inv (by omega)]
    -- Swap error sum `∑ p` inside `∑ d₁, ∑ d₂`
    have herr_swap :
        (∑ p ∈ P_strip, ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          E (p * Nat.lcm d₁ d₂)) =
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₁ _
      exact Finset.sum_comm
    linarith
  exact htotal_split

/-- Per-pair `(d1, d2)` Type I remainder bound on the strip `[A, B]`. -/
lemma strip_per_d1d2_error {X D_s A B D_ext : ℕ}
    (hA_ge4 : 4 ≤ A) (hDs2_lt_A_nat : D_s ^ 2 < A) (hBDs2_le_Dext : B * D_s ^ 2 ≤ D_ext)
    (hTI : (∑ q ∈ oddSqfModuli D_ext,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
        ((rho q : ℝ) / (q : ℝ)) * boxMainTerm X|) ≤ (X : ℝ) ^ ((74 : ℝ) / 100)) :
    ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
      (∑ p ∈ (Finset.Icc A B).filter Nat.Prime,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n),
          boxPrimeCount X n : ℕ) : ℝ) -
          ((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * boxMainTerm X|) ≤
      (X : ℝ) ^ ((74 : ℝ) / 100) := by
  set P_strip := (Finset.Icc A B).filter Nat.Prime
  set E : ℕ → ℝ := fun q =>
    |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
      ((rho q : ℝ) / (q : ℝ)) * boxMainTerm X|
  have hper_d1d2 : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
      (∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := by
    intro d₁ hd₁ d₂ hd₂
    have hd1_m := mem_selbergSupport_iff.mp hd₁
    have hd2_m := mem_selbergSupport_iff.mp hd₂
    set e := Nat.lcm d₁ d₂
    have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have he_le : e ≤ D_s ^ 2 := by
      have hmul_pos : 0 < d₁ * d₂ := Nat.mul_pos (by omega) (by omega)
      have : e ≤ d₁ * d₂ := Nat.le_of_dvd hmul_pos (Nat.lcm_dvd_mul d₁ d₂)
      nlinarith [hd1_m.2.1, hd2_m.2.1]
    have he_odd : Odd e := by
      have hodd_mul : Odd (d₁ * d₂) := hd1_m.2.2.1.mul hd2_m.2.2.1
      rcases Nat.even_or_odd e with ⟨r, hr⟩ | ho
      · exfalso
        have h2e : 2 ∣ e := ⟨r, by omega⟩
        have h2m : 2 ∣ d₁ * d₂ := dvd_trans h2e (Nat.lcm_dvd_mul d₁ d₂)
        rcases hodd_mul with ⟨t, ht⟩; rcases h2m with ⟨c, hc⟩; omega
      · exact ho
    have he_sqf : Squarefree e := by
      set g := Nat.gcd d₁ d₂
      have hg_dvd2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
      have hmul_e : d₁ * (d₂ / g) = e := by
        have hgl := Nat.gcd_mul_lcm d₁ d₂
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by omega)
        have h1 : g * (d₁ * (d₂ / g)) = g * e := by
          calc g * (d₁ * (d₂ / g)) = d₁ * (g * (d₂ / g)) := by ring
            _ = d₁ * d₂ := by rw [Nat.mul_div_cancel' hg_dvd2]
            _ = g * e := hgl.symm
        exact Nat.eq_of_mul_eq_mul_left hg_pos h1
      have hsqf_q : Squarefree (d₂ / g) := hd2_m.2.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hg_dvd2)
      have hcop_dq : Nat.Coprime d₁ (d₂ / g) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set r := (Nat.gcd d₁ (d₂ / g)).minFac
        have hr_pr : Nat.Prime r := Nat.minFac_prime hne
        have hr_dvd_g : r ∣ Nat.gcd d₁ (d₂ / g) := Nat.minFac_dvd _
        have hr_d1 : r ∣ d₁ := dvd_trans hr_dvd_g (Nat.gcd_dvd_left _ _)
        have hr_d2g : r ∣ d₂ / g := dvd_trans hr_dvd_g (Nat.gcd_dvd_right _ _)
        have hr_d2 : r ∣ d₂ := dvd_trans hr_d2g (Nat.div_dvd_of_dvd hg_dvd2)
        have hr_g : r ∣ g := Nat.dvd_gcd hr_d1 hr_d2
        have hr2_d2 : r * r ∣ d₂ := by
          rw [← Nat.mul_div_cancel' hg_dvd2]
          exact mul_dvd_mul hr_g hr_d2g
        exact Nat.squarefree_iff_prime_squarefree.mp hd2_m.2.2.2.1 r hr_pr hr2_d2
      rw [← hmul_e]
      exact (Nat.squarefree_mul hcop_dq).mpr ⟨hd1_m.2.2.2.1, hsqf_q⟩
    have hinj : Set.InjOn (fun p => p * e) (↑P_strip : Set ℕ) := by
      intro p₁ _ p₂ _ h; exact Nat.eq_of_mul_eq_mul_right he_pos h
    have hsub : P_strip.image (fun p => p * e) ⊆ oddSqfModuli D_ext := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
      have hp_odd : Odd p := by
        rcases hp_pr.eq_two_or_odd with rfl | hmod2
        · omega
        · exact Nat.odd_iff.mpr hmod2
      have hcop_pe : Nat.Coprime p e :=
        hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd he_pos hdvd; omega)
      unfold oddSqfModuli
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hp_pr.pos he_pos, ?_⟩, hp_odd.mul he_odd,
        (Nat.squarefree_mul hcop_pe).mpr ⟨hp_pr.squarefree, he_sqf⟩⟩
      calc p * e ≤ B * D_s ^ 2 := Nat.mul_le_mul hpB he_le
        _ ≤ D_ext := hBDs2_le_Dext
    calc (∑ p ∈ P_strip, E (p * e))
        = ∑ q ∈ P_strip.image (fun p => p * e), E q :=
          (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ q ∈ oddSqfModuli D_ext, E q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := hTI
  exact hper_d1d2

/-- Selberg `Lambda^2` upper bound on the rough strip `[X^(1/2 - delta), sqrt X]`. -/
theorem strip_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 100 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))) (Nat.sqrt X)).filter Nat.Prime,
          ∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ)) ≤
        C * δ * (boxMainTerm X / Real.log (X : ℝ)) := by
  refine ⟨50000000, by norm_num, fun δ hδ_pos hδ_le => ?_⟩
  rcases boxPrimeCount_typeI_extended with ⟨X₁, hX₁, htypeI⟩
  rcases boxMainTerm_lower with ⟨X₂, hX₂, hmain_lo⟩
  -- Asymptotic threshold X0(delta) ensuring all parameter inequalities hold for X >= X0
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (257 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) ∧
      2 * x ^ ((1 : ℝ) / 2000) ≤ x ^ ((1 : ℝ) / 1000) ∧
      (5 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) ∧
      x ^ ((2 : ℝ) / 1000) + 1 < x ^ ((1 : ℝ) / 2 - δ) ∧
      x ^ ((1 : ℝ) / 4) + 1 ≤ x ^ ((1 : ℝ) / 2 - δ) ∧
      1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ δ * Real.log x ∧
      1 / Real.log x ≤ δ ∧
      1 ≤ δ * Real.log x ∧
      x ^ ((502 : ℝ) / 1000) + 1 ≤ x ^ ((56 : ℝ) / 100) ∧
      128 * (Real.log x) ^ 2 / δ ≤ x ^ ((8 : ℝ) / 1000) := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, (257 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).eventually_ge_atTop 257
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, 2 * x ^ ((1 : ℝ) / 2000) ≤ x ^ ((1 : ℝ) / 1000) := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).eventually_ge_atTop 2,
        Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have hmul : x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) = x ^ ((1 : ℝ) / 1000) := by
        rw [← Real.rpow_add hx0]; norm_num
      nlinarith [Real.rpow_nonneg hx0.le ((1 : ℝ) / 2000)]
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, (5 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - δ)).eventually_ge_atTop 5
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((2 : ℝ) / 1000) + 1 < x ^ ((1 : ℝ) / 2 - δ) := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 / 2 - δ) - 2 / 1000)).eventually_gt_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((2 : ℝ) / 1000) * x ^ ((1 : ℝ) / 2 - δ - (2 : ℝ) / 1000) = x ^ ((1 : ℝ) / 2 - δ) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hge1 : 1 ≤ x ^ ((2 : ℝ) / 1000) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h5 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((1 : ℝ) / 4) + 1 ≤ x ^ ((1 : ℝ) / 2 - δ) := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 / 2 - δ) - 1 / 4)).eventually_ge_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2 - δ - (1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2 - δ) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hge1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, 1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ δ * Real.log x := by
      filter_upwards [h3, Real.tendsto_log_atTop.eventually_ge_atTop (1 / δ)] with x hx3 hlog
      have hdl : 1 ≤ δ * Real.log x := by
        have := mul_le_mul_of_nonneg_left hlog hδ_pos.le
        rwa [mul_one_div_cancel hδ_pos.ne'] at this
      have hinv : 1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    have h7 : ∀ᶠ x : ℝ in Filter.atTop, 1 / Real.log x ≤ δ ∧ 1 ≤ δ * Real.log x := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / δ),
        Filter.eventually_gt_atTop (1 : ℝ)] with x hlog hx1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hdl : 1 ≤ δ * Real.log x := by
        have := mul_le_mul_of_nonneg_left hlog hδ_pos.le
        rwa [mul_one_div_cancel hδ_pos.ne'] at this
      exact ⟨by rw [div_le_iff₀ hlog_pos]; linarith, hdl⟩
    have h9 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((502 : ℝ) / 1000) + 1 ≤ x ^ ((56 : ℝ) / 100) := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 56 / 100 - 502 / 1000)).eventually_ge_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((502 : ℝ) / 1000) * x ^ ((56 : ℝ) / 100 - (502 : ℝ) / 1000) = x ^ ((56 : ℝ) / 100) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hge1 : 1 ≤ x ^ ((502 : ℝ) / 1000) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h10 : ∀ᶠ x : ℝ in Filter.atTop, 128 * (Real.log x) ^ 2 / δ ≤ x ^ ((8 : ℝ) / 1000) := by
      have hlim := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (4 : ℝ) / 1000)
      have hbd := hlim.bound (by positivity : (0 : ℝ) < 1 / Real.sqrt (128 / δ))
      filter_upwards [hbd, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      have hpow_nn : 0 ≤ x ^ ((4 : ℝ) / 1000) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hpow_nn] at hx
      have hsq := mul_le_mul hx hx hlog_nn (by positivity)
      have hpow_sq : x ^ ((4 : ℝ) / 1000) * x ^ ((4 : ℝ) / 1000) = x ^ ((8 : ℝ) / 1000) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hsqrt_sq : (1 / Real.sqrt (128 / δ)) * (1 / Real.sqrt (128 / δ)) = δ / 128 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]; field_simp [hδ_pos.ne']
      have h1 : (Real.log x) ^ 2 ≤ (δ / 128) * x ^ ((8 : ℝ) / 1000) := by
        calc (Real.log x) ^ 2 = Real.log x * Real.log x := sq _
          _ ≤ (1 / Real.sqrt (128 / δ) * x ^ ((4 : ℝ) / 1000)) *
              (1 / Real.sqrt (128 / δ) * x ^ ((4 : ℝ) / 1000)) := hsq
          _ = ((1 / Real.sqrt (128 / δ)) * (1 / Real.sqrt (128 / δ))) *
              (x ^ ((4 : ℝ) / 1000) * x ^ ((4 : ℝ) / 1000)) := by ring
          _ = (δ / 128) * x ^ ((8 : ℝ) / 1000) := by rw [hsqrt_sq, hpow_sq]
      rw [div_le_iff₀ hδ_pos]
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h9, h10] with x c1 c2 c3 c4 c5 c6 c7 c9 c10
    exact ⟨c1, c2, c3, c4, c5, c6, c7.1, c7.2, c9, c10⟩
  rcases Filter.eventually_atTop.mp hev with ⟨R₀, hR₀⟩
  refine ⟨max (max X₁ X₂) (Nat.ceil R₀),
    le_trans hX₁ (le_trans (le_max_left _ _) (le_max_left _ _)), fun X hX => ?_⟩
  have hX_X1 : X₁ ≤ X := (le_max_left X₁ X₂).trans ((le_max_left _ _).trans hX)
  have hX_X2 : X₂ ≤ X := (le_max_right X₁ X₂).trans ((le_max_left _ _).trans hX)
  have hXR : R₀ ≤ (X : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  rcases hR₀ (X : ℝ) hXR with ⟨hDs_raw, hDs_half, hA_raw, hDs2_lt_A, hX14_le_A, hinvA, hinvLog, hδlog, h502, h8_dom⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  set D_s := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 1000))
  set A := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set B := Nat.sqrt X
  set P_strip := (Finset.Icc A B).filter Nat.Prime
  set D_ext := Nat.floor ((X : ℝ) ^ ((56 : ℝ) / 100))
  -- Basic parameter inequalities
  have hDs_ge : 256 ≤ D_s := by
    have h1 : (256 : ℝ) ≤ (D_s : ℝ) := by
      have := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 1000))).le; linarith
    exact_mod_cast h1
  have hA_ge4 : 4 ≤ A := by
    have h1 : (4 : ℝ) ≤ (A : ℝ) := by
      have := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))).le; linarith
    exact_mod_cast h1
  have hAB : A ≤ B := by
    rw [Nat.le_sqrt]
    have hA_le : (A : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hsq : (A : ℝ) * (A : ℝ) ≤ (X : ℝ) := by
      calc (A : ℝ) * (A : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
            mul_le_mul hA_le hA_le (by positivity) (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (1 - 2 * δ) := by rw [← Real.rpow_add hX_pos]; ring_nf
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hsq
  have hDs2_lt_A_nat : D_s ^ 2 < A := by
    have hDs_le : (D_s : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hDs2 : (D_s : ℝ) ^ 2 ≤ (X : ℝ) ^ ((2 : ℝ) / 1000) := by
      calc (D_s : ℝ) ^ 2 = (D_s : ℝ) * (D_s : ℝ) := sq _
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000) :=
          mul_le_mul hDs_le hDs_le (by positivity) (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ ((2 : ℝ) / 1000) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hA_gt : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
    have hreal : ((D_s ^ 2 : ℕ) : ℝ) < (A : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  have hDs_lt_A : D_s < A := by
    have : D_s ≤ D_s ^ 2 := Nat.le_self_pow (by norm_num) D_s
    omega
  have hBDs2_le_Dext : B * D_s ^ 2 ≤ D_ext := by
    have hB_le : (B : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (B : ℝ) ^ 2 ≤ (X : ℝ) := by
        have : B * B ≤ X := Nat.sqrt_le X
        rw [sq]; exact_mod_cast this
      calc (B : ℝ) = Real.sqrt ((B : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hsq
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hDs_le : (D_s : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hDs2 : (D_s : ℝ) ^ 2 ≤ (X : ℝ) ^ ((2 : ℝ) / 1000) := by
      calc (D_s : ℝ) ^ 2 = (D_s : ℝ) * (D_s : ℝ) := sq _
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000) :=
          mul_le_mul hDs_le hDs_le (by positivity) (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ ((2 : ℝ) / 1000) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hprod : ((B * D_s ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((502 : ℝ) / 1000) := by
      push_cast
      calc (B : ℝ) * (D_s : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((2 : ℝ) / 1000) :=
            mul_le_mul hB_le hDs2 (by positivity) (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ ((502 : ℝ) / 1000) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact Nat.le_floor (by linarith)
  -- Step 1-2: Pointwise Selberg upper bound and Main + Error decomposition
  set E : ℕ → ℝ := fun q =>
    |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
      ((rho q : ℝ) / (q : ℝ)) * boxMainTerm X|
  have htotal_split :
      (∑ p ∈ P_strip, ∑ m ∈ roughSet (X / p) p, (boxPrimeCount X (p * m) : ℝ)) ≤
      (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * boxMainTerm X * (1 / selbergSumG D_s) +
      ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂) :=
    strip_selberg_split (by omega) hDs_lt_A
  -- Step 3: Bound the Main Term `<= 49920000 * delta * (boxMainTerm X / log X)`
  have hmain_bound :
      (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * boxMainTerm X * (1 / selbergSumG D_s) ≤
      49920000 * δ * (boxMainTerm X / Real.log (X : ℝ)) := by
    have hlogA_ge : Real.log (X : ℝ) / 4 ≤ Real.log (A : ℝ) := by
      have hA_gt : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (A : ℝ) := by
        have := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))).le; linarith
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hA_gt
      rw [Real.log_rpow hX_pos] at hlog; linarith
    have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
    have hlogB_sub_logA : Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 2 * δ * Real.log (X : ℝ) := by
      have hB_le : (B : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsq : (B : ℝ) ^ 2 ≤ (X : ℝ) := by
          have : B * B ≤ X := Nat.sqrt_le X
          rw [sq]; exact_mod_cast this
        calc (B : ℝ) = Real.sqrt ((B : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hsq
          _ = (X : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      have hlogB : Real.log (B : ℝ) ≤ (1 / 2) * Real.log (X : ℝ) := by
        have := Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) hB_le
        rwa [Real.log_rpow hX_pos] at this
      have hA_gt : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) / 2 ≤ (A : ℝ) := by
        have := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))).le; linarith
      have hlogA : ((1 : ℝ) / 2 - δ) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (A : ℝ) := by
        have := Real.log_le_log (by positivity) hA_gt
        rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num),
          Real.log_rpow hX_pos] at this
        exact this
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hinvA_le : 1 / (A : ℝ) ≤ δ * Real.log (X : ℝ) := by
      have hA_gt : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
      exact (one_div_le_one_div_of_le (by linarith) hA_gt.le).trans hinvA
    have hstrip_sum : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) ≤ 192 * δ := by
      have hcheb := strip_rho_div_p_le hA_ge4 hAB
      have h12_div : 12 / Real.log (A : ℝ) ≤ 48 / Real.log (X : ℝ) := by
        rw [div_le_div_iff₀ hlogA_pos hlogX_pos]; linarith
      have h12_delta : 12 / Real.log (A : ℝ) ≤ 48 * δ := by
        calc 12 / Real.log (A : ℝ) ≤ 48 / Real.log (X : ℝ) := h12_div
          _ = 48 * (1 / Real.log (X : ℝ)) := by ring
          _ ≤ 48 * δ := mul_le_mul_of_nonneg_left hinvLog (by norm_num)
      have hterm2 : (12 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) ≤
          144 * δ := by
        have hbr : 1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 3 * δ * Real.log (X : ℝ) := by
          linarith
        have hbr_nn : 0 ≤ 1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ) := by
          have : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB)
          have : (0 : ℝ) ≤ 1 / (A : ℝ) := by positivity
          linarith
        calc (12 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ))
            ≤ (48 / Real.log (X : ℝ)) * (3 * δ * Real.log (X : ℝ)) :=
              mul_le_mul h12_div hbr hbr_nn (by positivity)
          _ = 144 * δ := by field_simp [hlogX_pos.ne']; ring
      linarith
    have hG_ge : Real.log (X : ℝ) / 260000 ≤ selbergSumG D_s := by
      have hDs_ge_pow : (X : ℝ) ^ ((1 : ℝ) / 2000) ≤ (D_s : ℝ) := by
        have hfl := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 1000))).le
        have h257 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := by linarith
        linarith
      have hlogDs : Real.log (X : ℝ) / 2000 ≤ Real.log (D_s : ℝ) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hDs_ge_pow
        rw [Real.log_rpow hX_pos] at this; linarith
      have hG := selbergSumG_lower hDs_ge
      linarith
    have hG_pos : 0 < selbergSumG D_s := by linarith
    have hinvG : 1 / selbergSumG D_s ≤ 260000 / Real.log (X : ℝ) := by
      rw [div_le_div_iff₀ hG_pos hlogX_pos]
      linarith
    have hmain_nn : 0 ≤ boxMainTerm X := by unfold boxMainTerm; positivity
    have hstrip_nn : 0 ≤ ∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * boxMainTerm X * (1 / selbergSumG D_s)
        ≤ (192 * δ) * boxMainTerm X * (260000 / Real.log (X : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right hstrip_sum hmain_nn
          exact mul_le_mul h1 hinvG (div_nonneg zero_le_one hG_pos.le) (by positivity)
      _ = 49920000 * δ * (boxMainTerm X / Real.log (X : ℝ)) := by ring
  -- Step 4: Bound the Error Term `<= delta * (boxMainTerm X / log X)` via `boxPrimeCount_typeI_extended`
  have herr_bound :
      (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤
      δ * (boxMainTerm X / Real.log (X : ℝ)) := by
    have hDext_pos : 1 ≤ D_ext := by
      calc 1 ≤ 4 * 256 ^ 2 := by norm_num
        _ ≤ B * D_s ^ 2 := Nat.mul_le_mul (hA_ge4.trans hAB) (Nat.pow_le_pow_left hDs_ge 2)
        _ ≤ D_ext := hBDs2_le_Dext
    have hTI := htypeI X hX_X1 D_ext hDext_pos le_rfl
    have hper_d1d2 : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
        (∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) :=
      strip_per_d1d2_error hA_ge4 hDs2_lt_A_nat hBDs2_le_Dext hTI
    have hcard_S : ((selbergSupport D_s).card : ℝ) ≤ (D_s : ℝ) := by
      have hsub : selbergSupport D_s ⊆ Finset.Icc 1 D_s := fun d hd =>
        Finset.mem_Icc.mpr ⟨(mem_selbergSupport_iff.mp hd).1, (mem_selbergSupport_iff.mp hd).2.1⟩
      have hle : (selbergSupport D_s).card ≤ D_s := by
        calc (selbergSupport D_s).card ≤ (Finset.Icc 1 D_s).card := Finset.card_le_card hsub
          _ = D_s := by rw [Nat.card_Icc]; omega
      exact_mod_cast hle
    have hDs_le : (D_s : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hsum_err :
        (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤
        (X : ℝ) ^ ((742 : ℝ) / 1000) := by
      calc (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
              ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂))
          ≤ ∑ _d₁ ∈ selbergSupport D_s, ∑ _d₂ ∈ selbergSupport D_s, (X : ℝ) ^ ((74 : ℝ) / 100) :=
            Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hper_d1d2 d₁ hd₁ d₂ hd₂))
        _ = ((selbergSupport D_s).card : ℝ) * ((selbergSupport D_s).card : ℝ) *
              (X : ℝ) ^ ((74 : ℝ) / 100) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000) *
              (X : ℝ) ^ ((74 : ℝ) / 100) := by
            have h1 := hcard_S.trans hDs_le
            have h2 := mul_le_mul h1 h1 (by positivity) (Real.rpow_nonneg hX_pos.le _)
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ ((742 : ℝ) / 1000) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have hbm := hmain_lo X hX_X2
    have h742_le : (X : ℝ) ^ ((742 : ℝ) / 1000) ≤
        δ * (((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) / Real.log (X : ℝ)) := by
      have hmul : (X : ℝ) ^ ((742 : ℝ) / 1000) * (128 * (Real.log (X : ℝ)) ^ 2 / δ) ≤
          (X : ℝ) ^ ((3 : ℝ) / 4) := by
        calc (X : ℝ) ^ ((742 : ℝ) / 1000) * (128 * (Real.log (X : ℝ)) ^ 2 / δ)
            ≤ (X : ℝ) ^ ((742 : ℝ) / 1000) * (X : ℝ) ^ ((8 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_left h8_dom (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hden_pos : 0 < 128 * (Real.log (X : ℝ)) ^ 2 / δ := by positivity
      have heq : δ * (((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) / Real.log (X : ℝ)) =
          (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * (Real.log (X : ℝ)) ^ 2 / δ) := by
        field_simp [hlogX_pos.ne', hδ_pos.ne']
      rw [heq, le_div_iff₀ hden_pos]
      exact hmul
    calc (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂))
        ≤ (X : ℝ) ^ ((742 : ℝ) / 1000) := hsum_err
      _ ≤ δ * (((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) / Real.log (X : ℝ)) := h742_le
      _ ≤ δ * (boxMainTerm X / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbm hlogX_pos.le) hδ_pos.le
  -- Combine Main Term + Error Term
  have hbm_nn : 0 ≤ δ * (boxMainTerm X / Real.log (X : ℝ)) :=
    mul_nonneg hδ_pos.le (div_nonneg (by unfold boxMainTerm; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlogX_pos.le)
  linarith

end StripUpperBoundTheorem

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
