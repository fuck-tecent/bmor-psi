import Mathlib
import Conjectures.Erdos.Beal55DigitPhase.FourierDigits
import Conjectures.Erdos.Beal55DigitPhase.CosetL2
import Conjectures.Erdos.Beal55DigitPhase.SumTools

open scoped BigOperators
open Finset

/- Adapted from Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond
   in goldbach-proofs at 9fa89c4cdf73341c84acc2a7f45eef5346152ebf (Apache-2.0).
   Renamed the namespace and adjusted module references for this proof. -/
namespace BealDigitMR

noncomputable section

-- Exact van der Corput bilinear inequality (keeps nonneg square inside r-sum)
lemma vdc_bilinear_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {M₁ M N₁ N R : ℕ} (hR1 : 1 ≤ R) (hRM : R ≤ M) :
    ∑ n₁ ∈ Finset.Ico N₁ (N₁ + N), ∑ n₂ ∈ Finset.Ico N₁ (N₁ + N),
      ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), f (m * n₁) * star (f (m * n₂))‖ ^ 2 ≤
      2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 / (R : ℝ) +
      (4 * (M : ℝ) / (R : ℝ)) *
        ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ Finset.Ico M₁ (M₁ + M),
          ‖∑ n ∈ Finset.Ico N₁ (N₁ + N), f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
  set I_N := Finset.Ico N₁ (N₁ + N)
  set I_M := Finset.Ico M₁ (M₁ + M)
  let W : ℤ → ℕ → ℂ := fun k n => if 0 ≤ k ∧ k < (M : ℤ) then f ((M₁ + k.toNat) * n) else 0
  have hW_norm : ∀ k n, ‖W k n‖ ≤ 1 := by
    intro k n; dsimp only [W]
    split_ifs
    · exact hf _
    · simp
  -- Step 1: For fixed n₁, n₂, R * ∑_{m ∈ I_M} f(m n₁) star(f(m n₂)) = ∑_{t < M+R} ∑_{j < R} W(t-j, n₁) star(W(t-j, n₂))
  have hshift : ∀ n₁ n₂ : ℕ,
      (R : ℂ) * ∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂)) =
      ∑ t ∈ range (M + R), ∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂) := by
    intro n₁ n₂
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ range R,
        ∑ t ∈ range (M + R), W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂) =
        ∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂)) := by
      intro j hj
      have hjlt : j < R := Finset.mem_range.mp hj
      have hsp : range (M + R) = range j ∪ Finset.Ico j (j + M) ∪ Finset.Ico (j + M) (M + R) := by
        ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hd1 : Disjoint (range j) (Finset.Ico j (j + M)) := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hd2 : Disjoint (range j ∪ Finset.Ico j (j + M)) (Finset.Ico (j + M) (M + R)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hd2, Finset.sum_union hd1]
      have hz1 : ∑ t ∈ range j, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hlt : t < j := Finset.mem_range.mp ht
        have hnot : ¬ (0 ≤ (t : ℤ) - (j : ℤ) ∧ (t : ℤ) - (j : ℤ) < (M : ℤ)) := by omega
        simp only [W, hnot, ite_false, zero_mul, mul_zero, star_zero]
      have hz3 : ∑ t ∈ Finset.Ico (j + M) (M + R),
          W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        simp only [Finset.mem_Ico] at ht
        have hnot : ¬ (0 ≤ (t : ℤ) - (j : ℤ) ∧ (t : ℤ) - (j : ℤ) < (M : ℤ)) := by omega
        simp only [W, hnot, ite_false, zero_mul, mul_zero, star_zero]
      rw [hz1, hz3, zero_add, add_zero]
      refine Finset.sum_bij (fun t _ => M₁ + (t - j)) ?_ ?_ ?_ ?_
      · intro t ht; simp only [I_M, Finset.mem_Ico] at ht ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro m hm; simp only [I_M, Finset.mem_Ico] at hm
        exact ⟨j + (m - M₁), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; simp only [Finset.mem_Ico] at ht
        have hcond : 0 ≤ (t : ℤ) - (j : ℤ) ∧ (t : ℤ) - (j : ℤ) < (M : ℤ) := by omega
        have htoNat : ((t : ℤ) - (j : ℤ)).toNat = t - j := by omega
        simp only [W, hcond, and_self, ite_true, htoNat]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Step 2: Cauchy-Schwarz in t ∈ range (M + R)
  have hcs : ∀ n₁ n₂ : ℕ,
      (R : ℝ) ^ 2 * ‖∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ ^ 2 ≤
      ((M + R : ℕ) : ℝ) *
        ∑ t ∈ range (M + R), ‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖ ^ 2 := by
    intro n₁ n₂
    have h1 : (R : ℝ) * ‖∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ ≤
        ∑ t ∈ range (M + R), ‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖ := by
      have hnorm : (R : ℝ) * ‖∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ =
          ‖(R : ℂ) * ∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [hnorm, hshift n₁ n₂]
      exact norm_sum_le _ _
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow] at hsq
    have hcs2 := sq_sum_le_card_mul_sum_sq (s := range (M + R))
      (f := fun t => ‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖)
    simp only [Finset.card_range] at hcs2
    exact le_trans hsq hcs2
  -- Step 3: Sum over n₁, n₂ ∈ I_N and turn the inner double sum into a nonnegative square
  have hexpand :
      ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
        ∑ t ∈ range (M + R), ‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖ ^ 2 =
      ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, ∑ t ∈ range (M + R),
        ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 := by
    have hC :
        ((∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ∑ t ∈ range (M + R),
            ‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j₁ ∈ range R, ∑ j₂ ∈ range R, ∑ t ∈ range (M + R),
            ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      have hL : ∀ n₁ n₂ t,
          ((‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
            (W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₁)) *
              star (W ((t : ℤ) - (j₁ : ℤ)) n₂ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) := by
        intro n₁ n₂ t
        have h1 : ((‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖ ^ 2 : ℝ) : ℂ) =
            (∑ j₁ ∈ range R, W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₁ : ℤ)) n₂)) *
              star (∑ j₂ ∈ range R, W ((t : ℤ) - (j₂ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [star_mul, star_mul, star_star]
        ring
      have hR : ∀ j₁ j₂ t,
          ((‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            (W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₁)) *
              star (W ((t : ℤ) - (j₁ : ℤ)) n₂ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) := by
        intro j₁ j₂ t
        have h1 : ((‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 : ℝ) : ℂ) =
            (∑ n₁ ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₁)) *
              star (∑ n₂ ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n₂ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n₁ _ => Finset.mul_sum _ _ _
      simp_rw [hL, hR]
      -- Swap (n₁, n₂, t, j₁, j₂) to (j₁, j₂, t, n₁, n₂)
      have h1 : ∀ n₁ n₂,
          ∑ t ∈ range (M + R), ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
            (W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₁)) *
              star (W ((t : ℤ) - (j₁ : ℤ)) n₂ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) =
          ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, ∑ t ∈ range (M + R),
            (W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₁)) *
              star (W ((t : ℤ) - (j₁ : ℤ)) n₂ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) := by
        intro n₁ n₂
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ n₂,
          ∑ n₁ ∈ I_N, ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, ∑ t ∈ range (M + R),
            (W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₁)) *
              star (W ((t : ℤ) - (j₁ : ℤ)) n₂ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) =
          ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, ∑ t ∈ range (M + R), ∑ n₁ ∈ I_N,
            (W ((t : ℤ) - (j₁ : ℤ)) n₁ * star (W ((t : ℤ) - (j₂ : ℤ)) n₁)) *
              star (W ((t : ℤ) - (j₁ : ℤ)) n₂ * star (W ((t : ℤ) - (j₂ : ℤ)) n₂)) := by
        intro n₂
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₂ _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    exact Complex.ofReal_injective hC
  -- Step 4: Bound each pair (j₁, j₂)
  have hpair : ∀ j₁ ∈ range R, ∀ j₂ ∈ range R,
      ∑ t ∈ range (M + R), ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 ≤
      (if j₁ = j₂ then (M : ℝ) * (N : ℝ) ^ 2 else 0) +
      (if j₁ < j₂ then ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + (j₂ - j₁)) * n) * star (f (m * n))‖ ^ 2 else 0) +
      (if j₂ < j₁ then ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + (j₁ - j₂)) * n) * star (f (m * n))‖ ^ 2 else 0) := by
    intro j₁ hj₁ j₂ hj₂
    have hj1lt : j₁ < R := Finset.mem_range.mp hj₁
    have hj2lt : j₂ < R := Finset.mem_range.mp hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · simp only [ne_of_lt hlt, ite_false, hlt, ite_true, not_lt.mpr (le_of_lt hlt), zero_add, add_zero]
      set r := j₂ - j₁
      have hzero : ∀ t ∈ range (M + R), t ∉ Finset.Ico j₂ (j₁ + M) →
          ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 = 0 := by
        intro t _ htnot
        simp only [Finset.mem_Ico] at htnot
        have h0 : ∀ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n) = 0 := by
          intro n _
          by_cases h1 : t < j₂
          · have hnot : ¬ (0 ≤ (t : ℤ) - (j₂ : ℤ) ∧ (t : ℤ) - (j₂ : ℤ) < (M : ℤ)) := by omega
            simp only [W, hnot, ite_false, zero_mul, mul_zero, star_zero]
          · have hnot : ¬ (0 ≤ (t : ℤ) - (j₁ : ℤ) ∧ (t : ℤ) - (j₁ : ℤ) < (M : ℤ)) := by omega
            simp only [W, hnot, ite_false, zero_mul, mul_zero, star_zero]
        rw [Finset.sum_eq_zero h0]; simp
      have hsub : Finset.Ico j₂ (j₁ + M) ⊆ range (M + R) := by
        intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
      rw [← Finset.sum_subset hsub hzero]
      have hbij :
          ∑ t ∈ Finset.Ico j₂ (j₁ + M),
            ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 =
          ∑ m ∈ Finset.Ico M₁ (M₁ + (M - r)), ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
        refine Finset.sum_bij (fun t _ => M₁ + (t - j₂)) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro m hm; simp only [Finset.mem_Ico] at hm
          exact ⟨j₂ + (m - M₁), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; simp only [Finset.mem_Ico] at ht
          have hc1 : 0 ≤ (t : ℤ) - (j₁ : ℤ) ∧ (t : ℤ) - (j₁ : ℤ) < (M : ℤ) := by omega
          have hc2 : 0 ≤ (t : ℤ) - (j₂ : ℤ) ∧ (t : ℤ) - (j₂ : ℤ) < (M : ℤ) := by omega
          have hn1 : ((t : ℤ) - (j₁ : ℤ)).toNat = (t - j₂) + r := by omega
          have hn2 : ((t : ℤ) - (j₂ : ℤ)).toNat = t - j₂ := by omega
          refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
          simp only [W, hc1, hc2, and_self, ite_true, hn1, hn2, add_assoc]
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => sq_nonneg _)
      simp only [I_M, Finset.mem_Ico] at hm ⊢; omega
    · subst heq
      simp only [ite_true, lt_irrefl, ite_false, add_zero]
      have hzero : ∀ t ∈ range (M + R), t ∉ Finset.Ico j₁ (j₁ + M) →
          ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n)‖ ^ 2 = 0 := by
        intro t _ htnot
        simp only [Finset.mem_Ico] at htnot
        have hnot : ¬ (0 ≤ (t : ℤ) - (j₁ : ℤ) ∧ (t : ℤ) - (j₁ : ℤ) < (M : ℤ)) := by omega
        have h0 : ∀ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n) = 0 :=
          fun n _ => by simp only [W, hnot, ite_false, zero_mul, mul_zero, star_zero]
        rw [Finset.sum_eq_zero h0]; simp
      have hsub : Finset.Ico j₁ (j₁ + M) ⊆ range (M + R) := by
        intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
      rw [← Finset.sum_subset hsub hzero]
      calc _ ≤ ∑ _t ∈ Finset.Ico j₁ (j₁ + M), (N : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun t _ => ?_
              have h1 : ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n)‖ ≤ (N : ℝ) := by
                calc _ ≤ ∑ n ∈ I_N, ‖W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n)‖ := norm_sum_le _ _
                  _ ≤ ∑ _n ∈ I_N, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
                        rw [norm_mul, norm_star]
                        calc ‖W ((t : ℤ) - (j₁ : ℤ)) n‖ * ‖W ((t : ℤ) - (j₁ : ℤ)) n‖ ≤ 1 * 1 :=
                              mul_le_mul (hW_norm _ _) (hW_norm _ _) (norm_nonneg _) zero_le_one
                          _ = 1 := one_mul 1
                  _ = (N : ℝ) := by simp [I_N]
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (M : ℝ) * (N : ℝ) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Ico, show j₁ + M - j₁ = M by omega, nsmul_eq_mul]
    · simp only [ne_of_gt hgt, ite_false, not_lt.mpr (le_of_lt hgt), hgt, ite_true, zero_add]
      set r := j₁ - j₂
      have hconj : ∀ t : ℕ,
          ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 =
          ‖∑ n ∈ I_N, W ((t : ℤ) - (j₂ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n)‖ ^ 2 := by
        intro t
        have h1 : (∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)) =
            star (∑ n ∈ I_N, W ((t : ℤ) - (j₂ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n)) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun n _ => by rw [star_mul, star_star]
        rw [h1, norm_star]
      simp_rw [hconj]
      have hzero : ∀ t ∈ range (M + R), t ∉ Finset.Ico j₁ (j₂ + M) →
          ‖∑ n ∈ I_N, W ((t : ℤ) - (j₂ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n)‖ ^ 2 = 0 := by
        intro t _ htnot
        simp only [Finset.mem_Ico] at htnot
        have h0 : ∀ n ∈ I_N, W ((t : ℤ) - (j₂ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n) = 0 := by
          intro n _
          by_cases h1 : t < j₁
          · have hnot : ¬ (0 ≤ (t : ℤ) - (j₁ : ℤ) ∧ (t : ℤ) - (j₁ : ℤ) < (M : ℤ)) := by omega
            simp only [W, hnot, ite_false, zero_mul, mul_zero, star_zero]
          · have hnot : ¬ (0 ≤ (t : ℤ) - (j₂ : ℤ) ∧ (t : ℤ) - (j₂ : ℤ) < (M : ℤ)) := by omega
            simp only [W, hnot, ite_false, zero_mul, mul_zero, star_zero]
        rw [Finset.sum_eq_zero h0]; simp
      have hsub : Finset.Ico j₁ (j₂ + M) ⊆ range (M + R) := by
        intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
      rw [← Finset.sum_subset hsub hzero]
      have hbij :
          ∑ t ∈ Finset.Ico j₁ (j₂ + M),
            ‖∑ n ∈ I_N, W ((t : ℤ) - (j₂ : ℤ)) n * star (W ((t : ℤ) - (j₁ : ℤ)) n)‖ ^ 2 =
          ∑ m ∈ Finset.Ico M₁ (M₁ + (M - r)), ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
        refine Finset.sum_bij (fun t _ => M₁ + (t - j₁)) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro m hm; simp only [Finset.mem_Ico] at hm
          exact ⟨j₁ + (m - M₁), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; simp only [Finset.mem_Ico] at ht
          have hc1 : 0 ≤ (t : ℤ) - (j₂ : ℤ) ∧ (t : ℤ) - (j₂ : ℤ) < (M : ℤ) := by omega
          have hc2 : 0 ≤ (t : ℤ) - (j₁ : ℤ) ∧ (t : ℤ) - (j₁ : ℤ) < (M : ℤ) := by omega
          have hn1 : ((t : ℤ) - (j₂ : ℤ)).toNat = (t - j₁) + r := by omega
          have hn2 : ((t : ℤ) - (j₁ : ℤ)).toNat = t - j₁ := by omega
          refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
          simp only [W, hc1, hc2, and_self, ite_true, hn1, hn2, add_assoc]
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => sq_nonneg _)
      simp only [I_M, Finset.mem_Ico] at hm ⊢; omega
  -- Step 5: Sum hpair over j₁, j₂ ∈ range R and divide by R^2
  have hsum_j :
      ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, ∑ t ∈ range (M + R),
        ‖∑ n ∈ I_N, W ((t : ℤ) - (j₁ : ℤ)) n * star (W ((t : ℤ) - (j₂ : ℤ)) n)‖ ^ 2 ≤
      (R : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) +
      2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
    have hs := Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hpair j₁ hj₁ j₂ hj₂
    simp_rw [Finset.sum_add_distrib] at hs
    have hdiag : ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, (if j₁ = j₂ then (M : ℝ) * (N : ℝ) ^ 2 else 0) =
        (R : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) := by
      have h1 : ∀ j₁ ∈ range R, ∑ j₂ ∈ range R, (if j₁ = j₂ then (M : ℝ) * (N : ℝ) ^ 2 else 0) =
          (M : ℝ) * (N : ℝ) ^ 2 := fun j₁ hj₁ => by simp [hj₁]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlt :
        ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
          (if j₁ < j₂ then ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + (j₂ - j₁)) * n) * star (f (m * n))‖ ^ 2 else 0) ≤
        (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
      have hin : ∀ j₁ ∈ range R,
          ∑ j₂ ∈ range R,
            (if j₁ < j₂ then ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + (j₂ - j₁)) * n) * star (f (m * n))‖ ^ 2 else 0) ≤
          ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
        intro j₁ hj₁
        have hj1lt : j₁ < R := Finset.mem_range.mp hj₁
        rw [← Finset.sum_filter]
        have hbij :
            ∑ j₂ ∈ (range R).filter (fun j₂ => j₁ < j₂),
              ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + (j₂ - j₁)) * n) * star (f (m * n))‖ ^ 2 =
            ∑ r ∈ Finset.Ico 1 (R - j₁),
              ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
          refine Finset.sum_bij (fun j₂ _ => j₂ - j₁) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j₂ hj₂; simp only [Finset.mem_filter, Finset.mem_range] at hj₂
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
          · intro r hr; simp only [Finset.mem_Ico] at hr
            exact ⟨j₁ + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        simp only [Finset.mem_Ico] at hr ⊢; omega
      calc _ ≤ ∑ _j₁ ∈ range R, ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 :=
            Finset.sum_le_sum hin
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgt :
        ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
          (if j₂ < j₁ then ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + (j₁ - j₂)) * n) * star (f (m * n))‖ ^ 2 else 0) ≤
        (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
      rw [Finset.sum_comm]; exact hlt
    linarith
  -- Combine Steps 2, 3, 5 and divide by R^2
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hMR_le : ((M + R : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : M + R ≤ 2 * M)
  have htot :
      (R : ℝ) ^ 2 * ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ ^ 2 ≤
      (2 * (M : ℝ)) * ((R : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) +
        2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2) := by
    have h1 : (R : ℝ) ^ 2 * ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ ^ 2 ≤
        ((M + R : ℕ) : ℝ) * ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          ∑ t ∈ range (M + R), ‖∑ j ∈ range R, W ((t : ℤ) - (j : ℤ)) n₁ * star (W ((t : ℤ) - (j : ℤ)) n₂)‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun n₂ _ => hcs n₁ n₂
    rw [hexpand] at h1
    have hnn : 0 ≤ (R : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) +
        2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
      have : 0 ≤ ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hsum_j (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hMR_le hnn))
  have hdiv := div_le_div_of_nonneg_right htot (sq_nonneg (R : ℝ))
  have hLsimp : ((R : ℝ) ^ 2 * ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ ^ 2) / (R : ℝ) ^ 2 =
      ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ‖∑ m ∈ I_M, f (m * n₁) * star (f (m * n₂))‖ ^ 2 := by
    field_simp [ne_of_gt hRpos]
  have hRsimp : (2 * (M : ℝ) * ((R : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) +
        2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2)) / (R : ℝ) ^ 2 =
      2 * (M : ℝ) ^ 2 * (N : ℝ) ^ 2 / (R : ℝ) +
      (4 * (M : ℝ) / (R : ℝ)) * ∑ r ∈ Finset.Ico 1 R, ∑ m ∈ I_M, ‖∑ n ∈ I_N, f ((m + r) * n) * star (f (m * n))‖ ^ 2 := by
    field_simp [ne_of_gt hRpos]
    ring
  rwa [hLsimp, hRsimp] at hdiv

-- Linear Fejer carry bad-pair bound for (m, n) ∈ Ico M₁ (M₁ + M) × Ico N₁ (N₁ + N)
lemma carry_bad_pairs_bound {Q M₁ M N₁ N H : ℕ} {Δ : ℝ}
    (hH : 1 ≤ H) (hN1 : 1 ≤ N₁) (hΔ : Δ ≤ 1 / (6 * (H : ℝ)))
    (h2HN : 2 * H * (N₁ + N) < Q) :
    (((Finset.Ico M₁ (M₁ + M) ×ˢ Finset.Ico N₁ (N₁ + N)).filter
        (fun p => (Q : ℝ) * (1 - Δ) ≤ ((p.1 * p.2 % Q : ℕ) : ℝ))).card : ℝ) ≤
      4 * (M : ℝ) * (N : ℝ) / (H : ℝ) +
        4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ)) := by
  set I_M := Finset.Ico M₁ (M₁ + M)
  set I_N := Finset.Ico N₁ (N₁ + N)
  have hQpos : 0 < Q := by nlinarith
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  -- Step 1: Fejer lower bound on indicator
  have hfejer :
      (((I_M ×ˢ I_N).filter (fun p => (Q : ℝ) * (1 - Δ) ≤ ((p.1 * p.2 % Q : ℕ) : ℝ))).card : ℝ) ≤
      (4 / ((H : ℝ) ^ 2)) *
        ∑ n ∈ I_N, ∑ m ∈ I_M, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 := by
    have hcard :
        (((I_M ×ˢ I_N).filter (fun p => (Q : ℝ) * (1 - Δ) ≤ ((p.1 * p.2 % Q : ℕ) : ℝ))).card : ℝ) =
        ∑ n ∈ I_N, ∑ m ∈ I_M, if (Q : ℝ) * (1 - Δ) ≤ ((m * n % Q : ℕ) : ℝ) then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    split_ifs with hcond
    · have hdist : distInt (((m * n : ℕ) : ℝ) / (Q : ℝ)) ≤ Δ := by
        have hdm := Nat.div_add_mod (m * n) Q
        have hrem_lt : m * n % Q < Q := Nat.mod_lt (m * n) hQpos
        have harg : ((m * n : ℕ) : ℝ) / (Q : ℝ) - ((m * n / Q + 1 : ℕ) : ℤ) =
            (((m * n % Q : ℕ) : ℝ) - (Q : ℝ)) / (Q : ℝ) := by
          have hdmR : ((m * n : ℕ) : ℝ) = (Q : ℝ) * ((m * n / Q : ℕ) : ℝ) + ((m * n % Q : ℕ) : ℝ) := by
            exact_mod_cast hdm.symm
          rw [hdmR, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
          field_simp [hQne]; ring
        have hle := distInt_le_abs_sub_int (((m * n : ℕ) : ℝ) / (Q : ℝ)) ((m * n / Q + 1 : ℕ) : ℤ)
        rw [harg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Q)] at hle
        have hsub_np : ((m * n % Q : ℕ) : ℝ) - (Q : ℝ) ≤ 0 := by
          have : ((m * n % Q : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_of_lt hrem_lt
          linarith
        rw [abs_of_nonpos hsub_np] at hle
        have hnum : -(((m * n % Q : ℕ) : ℝ) - (Q : ℝ)) ≤ (Q : ℝ) * Δ := by linarith
        calc distInt (((m * n : ℕ) : ℝ) / (Q : ℝ))
            ≤ -(((m * n % Q : ℕ) : ℝ) - (Q : ℝ)) / (Q : ℝ) := hle
          _ ≤ ((Q : ℝ) * Δ) / (Q : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
          _ = Δ := by field_simp [hQne]
      have hlow := fejer_kernel_lower hH (((m * n : ℕ) : ℝ) / (Q : ℝ)) (le_trans hdist hΔ)
      have h4 : (1 : ℝ) ≤ (4 / (H : ℝ)) * ((1 / (H : ℝ)) *
          ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 / (H : ℝ))
        have h1 : (4 / (H : ℝ)) * ((H : ℝ) / 4) = 1 := by field_simp [ne_of_gt hHpos]
        linarith
      calc (1 : ℝ) ≤ (4 / (H : ℝ)) * ((1 / (H : ℝ)) *
            ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2) := h4
        _ = (4 / ((H : ℝ) ^ 2)) *
            ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 := by ring
    · positivity
  -- Step 2: Expand ‖∑ j < H, ...‖^2 for each fixed n ∈ I_N
  have hexp_n : ∀ n ∈ I_N,
      ∑ m ∈ I_M, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 ≤
        (H : ℝ) * (M : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ := by
    intro n _
    have hC :
        ((∑ m ∈ I_M, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ∑ m ∈ I_M, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ)) := by
      simp only [Complex.ofReal_sum]
      have hpt : ∀ m ∈ I_M,
          ((‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
          ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
            eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ)) := by
        intro m _
        have hsq : ((‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
            (∑ j₁ ∈ range H, eAdd ((j₁ : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))) *
              star (∑ j₂ ∈ range H, eAdd ((j₂ : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [star_eAdd, ← eAdd_add]
        refine congrArg eAdd ?_
        push_cast; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    have hre : ∑ m ∈ I_M, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (∑ m ∈ I_M, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))).re := by
      have h := congrArg Complex.re hC
      rw [Complex.ofReal_re, Complex.re_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Complex.re_sum]
    rw [hre]
    have hpair : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H,
        (∑ m ∈ I_M, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))).re ≤
        (if j₁ = j₂ then (M : ℝ) else 0) +
        (if j₂ < j₁ then ‖∑ m ∈ I_M, eAdd (((j₁ - j₂ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ else 0) +
        (if j₁ < j₂ then ‖∑ m ∈ I_M, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ else 0) := by
      intro j₁ _ j₂ _
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · simp only [ne_of_lt hlt, ite_false, not_lt.mpr (le_of_lt hlt), hlt, ite_true, zero_add]
        have hconj : ∑ m ∈ I_M, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ)) =
            star (∑ m ∈ I_M, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [star_eAdd]; refine congrArg eAdd ?_; rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
        rw [hconj, Complex.star_def, Complex.conj_re]; exact Complex.re_le_norm _
      · simp only [I_M, ite_true, lt_irrefl, ite_false, add_zero, sub_self, zero_mul, zero_div,
          eAdd_zero, Finset.sum_const, Nat.card_Ico, show M₁ + M - M₁ = M by omega,
          nsmul_eq_mul, mul_one, Complex.natCast_re, le_refl]
      · simp only [ne_of_gt hgt, ite_false, hgt, ite_true, not_lt.mpr (le_of_lt hgt), zero_add, add_zero]
        have heq : ∑ m ∈ I_M, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ)) =
            ∑ m ∈ I_M, eAdd (((j₁ - j₂ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ)) := by
          refine Finset.sum_congr rfl fun m _ => congrArg eAdd ?_
          rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; ring
        rw [heq]; exact Complex.re_le_norm _
    have hs := Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hpair j₁ hj₁ j₂ hj₂
    simp_rw [Finset.sum_add_distrib] at hs
    have hdiag : ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, (if j₁ = j₂ then (M : ℝ) else 0) = (H : ℝ) * (M : ℝ) := by
      have h1 : ∀ j₁ ∈ range H, ∑ j₂ ∈ range H, (if j₁ = j₂ then (M : ℝ) else 0) = (M : ℝ) :=
        fun j₁ hj₁ => by simp [hj₁]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlt_sum :
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (if j₁ < j₂ then ‖∑ m ∈ I_M, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ else 0) ≤
        (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ := by
      have hin : ∀ j₁ ∈ range H,
          ∑ j₂ ∈ range H,
            (if j₁ < j₂ then ‖∑ m ∈ I_M, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ else 0) ≤
          ∑ h ∈ Finset.Ico 1 H, ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ := by
        intro j₁ hj₁
        have hj1lt : j₁ < H := Finset.mem_range.mp hj₁
        rw [← Finset.sum_filter]
        have hbij :
            ∑ j₂ ∈ (range H).filter (fun j₂ => j₁ < j₂),
              ‖∑ m ∈ I_M, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ =
            ∑ h ∈ Finset.Ico 1 (H - j₁),
              ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ := by
          refine Finset.sum_bij (fun j₂ _ => j₂ - j₁) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j₂ hj₂; simp only [Finset.mem_filter, Finset.mem_range] at hj₂
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
          · intro h hh; simp only [Finset.mem_Ico] at hh
            exact ⟨j₁ + h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun _ _ _ => norm_nonneg _)
        simp only [Finset.mem_Ico] at hh ⊢; omega
      calc _ ≤ ∑ _j₁ ∈ range H, ∑ h ∈ Finset.Ico 1 H,
            ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ := Finset.sum_le_sum hin
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgt_sum :
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (if j₂ < j₁ then ‖∑ m ∈ I_M, eAdd (((j₁ - j₂ : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ else 0) ≤
        (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ := by
      rw [Finset.sum_comm]; exact hlt_sum
    linarith
  -- Step 3: Bound each linear geometric sum in m ∈ I_M by Q / (2 * h * n)
  have hgeom : ∀ n ∈ I_N, ∀ h ∈ Finset.Ico 1 H,
      ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ ≤
        (Q : ℝ) / (2 * (h : ℝ) * (n : ℝ)) := by
    intro n hn h hh
    simp only [I_N, Finset.mem_Ico] at hn hh
    have hshift :
        ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ =
        ‖∑ m' ∈ range M, eAdd ((m' : ℝ) * (((h * n : ℕ) : ℝ) / (Q : ℝ)))‖ := by
      have heq :
          ∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ)) =
          eAdd ((h : ℝ) * ((M₁ * n : ℕ) : ℝ) / (Q : ℝ)) *
            ∑ m' ∈ range M, eAdd ((m' : ℝ) * (((h * n : ℕ) : ℝ) / (Q : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m - M₁) ?_ ?_ ?_ ?_
        · intro m hm; simp only [I_M, Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
        · intro a ha b hb hab; simp only [I_M, Finset.mem_Ico] at ha hb; omega
        · intro m' hm'; simp only [Finset.mem_range] at hm'
          exact ⟨M₁ + m', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [I_M, Finset.mem_Ico] at hm
          rw [← eAdd_add]; refine congrArg eAdd ?_
          have hm_eq : m = M₁ + (m - M₁) := by omega
          conv_lhs => rw [hm_eq]
          push_cast; ring
      rw [heq, norm_mul, norm_eAdd, one_mul]
    rw [hshift]
    have hhn_pos : 0 < h * n := Nat.mul_pos (by omega) (by omega)
    have h2hn_lt : 2 * (h * n) < Q := by
      have h1 : h * n < H * (N₁ + N) := Nat.mul_lt_mul_of_lt_of_lt hh.2 hn.2
      nlinarith
    have hdist_eq : distInt (((h * n : ℕ) : ℝ) / (Q : ℝ)) = ((h * n : ℕ) : ℝ) / (Q : ℝ) := by
      unfold distInt
      have hpos : 0 < ((h * n : ℕ) : ℝ) / (Q : ℝ) := by positivity
      have hlt : ((h * n : ℕ) : ℝ) / (Q : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : 2 * ((h * n : ℕ) : ℝ) < (Q : ℝ) := by exact_mod_cast h2hn_lt
        linarith
      have hround0 : round (((h * n : ℕ) : ℝ) / (Q : ℝ)) = 0 := by
        rw [round_eq_zero_iff]
        simp only [Set.mem_Ico]; constructor <;> linarith
      rw [hround0, Int.cast_zero, sub_zero, abs_of_pos hpos]
    have hinv := norm_geom_eAdd_le_inv M (((h * n : ℕ) : ℝ) / (Q : ℝ)) (by rw [hdist_eq]; positivity)
    rw [hdist_eq] at hinv
    have hsimp : 1 / (2 * (((h * n : ℕ) : ℝ) / (Q : ℝ))) = (Q : ℝ) / (2 * (h : ℝ) * (n : ℝ)) := by
      rw [Nat.cast_mul]
      have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hQne, hhne, hnne]
    rwa [hsimp] at hinv
  -- Step 4: Sum over n ∈ I_N and h ∈ Ico 1 H
  have hsum_hn :
      ∑ n ∈ I_N, ∑ h ∈ Finset.Ico 1 H, ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ ≤
        ((Q : ℝ) / 2) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ)) := by
    have h1 : ∑ n ∈ I_N, ∑ h ∈ Finset.Ico 1 H, ‖∑ m ∈ I_M, eAdd ((h : ℝ) * ((m * n : ℕ) : ℝ) / (Q : ℝ))‖ ≤
        ((Q : ℝ) / 2) * (∑ n ∈ I_N, (1 : ℝ) / (n : ℝ)) * (∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / (h : ℝ)) := by
      calc _ ≤ ∑ n ∈ I_N, ∑ h ∈ Finset.Ico 1 H, (Q : ℝ) / (2 * (h : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun h hh => hgeom n hn h hh
        _ = ((Q : ℝ) / 2) * (∑ n ∈ I_N, (1 : ℝ) / (n : ℝ)) * (∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / (h : ℝ)) := by
            conv_rhs => lhs; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
    have hsum_n : ∑ n ∈ I_N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log ((N₁ + N : ℕ) : ℝ) := by
      have hsub : I_N ⊆ Finset.Icc 1 (N₁ + N) := by
        intro n hn; simp only [I_N, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        (sum_inv_le_one_add_log (N₁ + N) (by omega))
    have hsum_h : ∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / (h : ℝ) ≤ 1 + Real.log (H : ℝ) := by
      have hsub : Finset.Ico 1 H ⊆ Finset.Icc 1 H := by
        intro h hh; simp only [Finset.mem_Ico, Finset.mem_Icc] at hh ⊢; omega
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        (sum_inv_le_one_add_log H hH)
    have hprod_le : (∑ n ∈ I_N, (1 : ℝ) / (n : ℝ)) * (∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / (h : ℝ)) ≤
        (1 + Real.log ((N₁ + N : ℕ) : ℝ)) * (1 + Real.log (H : ℝ)) :=
      mul_le_mul hsum_n hsum_h (Finset.sum_nonneg fun _ _ => by positivity)
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ N₁ + N)); linarith)
    calc _ ≤ ((Q : ℝ) / 2) * ((∑ n ∈ I_N, (1 : ℝ) / (n : ℝ)) * (∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / (h : ℝ))) := by
            linarith
      _ ≤ ((Q : ℝ) / 2) * ((1 + Real.log ((N₁ + N : ℕ) : ℝ)) * (1 + Real.log (H : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ((Q : ℝ) / 2) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ)) := by ring
  -- Combine Steps 1, 2, 4
  have htot_sum :
      ∑ n ∈ I_N, ∑ m ∈ I_M, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((m * n : ℕ) : ℝ) / (Q : ℝ)))‖ ^ 2 ≤
      (H : ℝ) * (M : ℝ) * (N : ℝ) +
      (H : ℝ) * (Q : ℝ) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ)) := by
    have h1 := Finset.sum_le_sum hexp_n
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, show N₁ + N - N₁ = N by omega,
      nsmul_eq_mul, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hsum_hn (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ))
    linarith
  have hfinal := le_trans hfejer (mul_le_mul_of_nonneg_left htot_sum (by positivity))
  have hrhs_eq :
      (4 / ((H : ℝ) ^ 2)) * ((H : ℝ) * (M : ℝ) * (N : ℝ) +
        (H : ℝ) * (Q : ℝ) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) =
      4 * (M : ℝ) * (N : ℝ) / (H : ℝ) +
        4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ)) := by
    field_simp [ne_of_gt hHpos]
  rwa [hrhs_eq] at hfinal


-- Carry truncation lemma for multiplicative shifts fDigit ((m + r) * n) * star (fDigit (m * n))
lemma carry_truncation_mul_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam M₁ M N₁ N r : ℕ} {Δ : ℝ}
    (hrN : ((r * (N₁ + N) : ℕ) : ℝ) ≤ ((q ^ lam : ℕ) : ℝ) * Δ) :
    let Q := q ^ lam
    let I_M := Finset.Ico M₁ (M₁ + M)
    let I_N := Finset.Ico N₁ (N₁ + N)
    ∑ m ∈ I_M, ‖∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ ^ 2 ≤
      2 * ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ^ 2 +
      8 * (N : ℝ) * (((I_M ×ˢ I_N).filter
        (fun p => (Q : ℝ) * (1 - Δ) ≤ ((p.1 * p.2 % Q : ℕ) : ℝ))).card : ℝ) := by
  intro Q I_M I_N
  have hQpos : 0 < Q := pow_pos (by omega) lam
  -- Pointwise equality whenever m * n % Q < Q * (1 - Δ)
  have hno_carry : ∀ m n : ℕ, n ∈ I_N →
      ((m * n % Q : ℕ) : ℝ) < (Q : ℝ) * (1 - Δ) →
      fDigit q α ((m + r) * n) * star (fDigit q α (m * n)) =
      fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n)) := by
    intro m n hn hgood
    have hn_lt : n < N₁ + N := (Finset.mem_Ico.mp hn).2
    have hrn_le : ((r * n : ℕ) : ℝ) ≤ (Q : ℝ) * Δ := by
      have h1 : r * n ≤ r * (N₁ + N) := Nat.mul_le_mul_left r (le_of_lt hn_lt)
      exact le_trans (by exact_mod_cast h1) hrN
    have hsum_lt : m * n % Q + r * n < Q := by
      have hR : ((m * n % Q + r * n : ℕ) : ℝ) < (Q : ℝ) := by
        rw [Nat.cast_add]; linarith
      exact_mod_cast hR
    set a := m * n / Q
    set b := m * n % Q
    have hb_lt : b < Q := Nat.mod_lt (m * n) hQpos
    have hmn_eq : m * n = a * Q + b := by
      have h := Nat.div_add_mod (m * n) Q
      rw [mul_comm] at h; exact h.symm
    have hmrn_eq : (m + r) * n = a * Q + (b + r * n) := by
      calc (m + r) * n = m * n + r * n := by ring
        _ = a * Q + b + r * n := by rw [hmn_eq]
        _ = a * Q + (b + r * n) := by ring
    have hf1 : fDigit q α (m * n) = fDigit q α a * fDigit q α b := by
      rw [hmn_eq]; exact fDigit_mul_pow_add hq α lam a b hb_lt
    have hf2 : fDigit q α ((m + r) * n) = fDigit q α a * fDigit q α (b + r * n) := by
      rw [hmrn_eq]; exact fDigit_mul_pow_add hq α lam a (b + r * n) hsum_lt
    have ht1 : fTrunc q α lam (m * n) = fDigit q α b := rfl
    have ht2 : fTrunc q α lam ((m + r) * n) = fDigit q α (b + r * n) := by
      unfold fTrunc
      have hmod : (m + r) * n % Q = b + r * n := by
        rw [hmrn_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsum_lt]
      rw [hmod]
    rw [hf1, hf2, ht1, ht2, star_mul]
    have hunit : fDigit q α a * star (fDigit q α a) = 1 := by
      unfold fDigit
      rw [star_eAdd, ← eAdd_add, add_neg_cancel, eAdd_zero]
    calc fDigit q α a * fDigit q α (b + r * n) * (star (fDigit q α b) * star (fDigit q α a))
        = (fDigit q α a * star (fDigit q α a)) * (fDigit q α (b + r * n) * star (fDigit q α b)) := by ring
      _ = fDigit q α (b + r * n) * star (fDigit q α b) := by rw [hunit, one_mul]
  -- Bound each m ∈ I_M separately
  have hper_m : ∀ m ∈ I_M,
      ‖∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ ^ 2 ≤
      2 * ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ^ 2 +
      8 * (N : ℝ) * (((I_N.filter (fun n => (Q : ℝ) * (1 - Δ) ≤ ((m * n % Q : ℕ) : ℝ))).card : ℝ)) := by
    intro m _
    set A := ∑ n ∈ I_N, fDigit q α ((m + r) * n) * star (fDigit q α (m * n))
    set B := ∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))
    have htri : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by
      simpa only [add_sub_cancel] using norm_add_le B (A - B)
    have hsq : ‖A‖ ^ 2 ≤ 2 * ‖B‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
      have h1 : ‖A‖ ^ 2 ≤ (‖B‖ + ‖A - B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖B‖ - ‖A - B‖)]
    set bad_m := I_N.filter (fun n => (Q : ℝ) * (1 - Δ) ≤ ((m * n % Q : ℕ) : ℝ))
    have hdiff : ‖A - B‖ ≤ 2 * (bad_m.card : ℝ) := by
      have hsub : A - B = ∑ n ∈ bad_m,
          (fDigit q α ((m + r) * n) * star (fDigit q α (m * n)) -
           fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))) := by
        simp only [A, B, ← Finset.sum_sub_distrib]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        split_ifs with hbad
        · rfl
        · push_neg at hbad
          rw [hno_carry m n hn hbad, sub_self]
      rw [hsub]
      calc ‖∑ n ∈ bad_m, _‖
          ≤ ∑ n ∈ bad_m, ‖fDigit q α ((m + r) * n) * star (fDigit q α (m * n)) -
              fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ bad_m, (2 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              calc _ ≤ ‖fDigit q α ((m + r) * n) * star (fDigit q α (m * n))‖ +
                      ‖fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ := norm_sub_le _ _
                _ = 2 := by
                      rw [norm_mul, norm_star, norm_mul, norm_star,
                        norm_fDigit, norm_fDigit, norm_fTrunc, norm_fTrunc]; norm_num
        _ = 2 * (bad_m.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_le : (bad_m.card : ℝ) ≤ (N : ℝ) := by
      have h1 : bad_m.card ≤ I_N.card := Finset.card_filter_le _ _
      rw [Nat.card_Ico, show N₁ + N - N₁ = N by omega] at h1
      exact_mod_cast h1
    have hdiff_sq : 2 * ‖A - B‖ ^ 2 ≤ 8 * (N : ℝ) * (bad_m.card : ℝ) := by
      have h1 : ‖A - B‖ ^ 2 ≤ (2 * (bad_m.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      nlinarith [show (0 : ℝ) ≤ (bad_m.card : ℝ) by positivity]
    linarith
  have hsum := Finset.sum_le_sum hper_m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hcard_eq :
      ∑ m ∈ I_M, ((I_N.filter (fun n => (Q : ℝ) * (1 - Δ) ≤ ((m * n % Q : ℕ) : ℝ))).card : ℝ) =
      (((I_M ×ˢ I_N).filter (fun p => (Q : ℝ) * (1 - Δ) ≤ ((p.1 * p.2 % Q : ℕ) : ℝ))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
  rwa [hcard_eq] at hsum

-- Sum of a Q-periodic nonnegative function over Ico M₁ (M₁ + M)
lemma sum_Ico_periodic_le {Q M₁ M : ℕ} (hQ : 0 < Q) (g : ℕ → ℝ) (hg_nn : ∀ m, 0 ≤ g m)
    (hg_per : ∀ m, g (m + Q) = g m) :
    ∑ m ∈ Finset.Ico M₁ (M₁ + M), g m ≤
      ((M / Q + 1 : ℕ) : ℝ) * ∑ m₀ ∈ range Q, g m₀ := by
  have hg_mod : ∀ m, g m = g (m % Q) := by
    intro m
    have hmul : ∀ k n : ℕ, g (n + k * Q) = g n := by
      intro k n
      induction k with
      | zero => simp
      | succ k ih =>
        have : n + (k + 1) * Q = (n + k * Q) + Q := by ring
        rw [this, hg_per, ih]
    have hdm := Nat.div_add_mod m Q
    calc g m = g (m % Q + (m / Q) * Q) := by congr 1; linarith
      _ = g (m % Q) := hmul (m / Q) (m % Q)
  have hblock : ∀ a : ℕ, ∑ m ∈ Finset.Ico a (a + Q), g m = ∑ m₀ ∈ range Q, g m₀ := by
    intro a
    refine Finset.sum_bij (fun m _ => m % Q) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt m hQ)
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_Ico] at hm₁ hm₂
      have h1 := Nat.div_add_mod m₁ Q
      have h2 := Nat.div_add_mod m₂ Q
      have hlt1 : m₁ < m₂ + Q := by omega
      have hlt2 : m₂ < m₁ + Q := by omega
      have hqeq : m₁ / Q = m₂ / Q := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : Q * (m₁ / Q + 1) ≤ Q * (m₂ / Q) := Nat.mul_le_mul_left Q hlt
          linarith
        · have : Q * (m₂ / Q + 1) ≤ Q * (m₁ / Q) := Nat.mul_le_mul_left Q hgt
          linarith
      rw [← h1, ← h2, hqeq, heq]
    · intro r hr
      have hrlt : r < Q := Finset.mem_range.mp hr
      set m := if a % Q ≤ r then a + (r - a % Q) else a + Q + r - a % Q
      have hm_mem : m ∈ Finset.Ico a (a + Q) := by
        simp only [Finset.mem_Ico, m]
        have ha_lt : a % Q < Q := Nat.mod_lt a hQ
        split_ifs <;> omega
      refine ⟨m, hm_mem, ?_⟩
      simp only [m]
      have hdm := Nat.div_add_mod a Q
      rw [mul_comm] at hdm
      have ha_lt : a % Q < Q := Nat.mod_lt a hQ
      split_ifs with hle
      · have hmeq : a + (r - a % Q) = (a / Q) * Q + r := by omega
        rw [hmeq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
      · have hmeq : a + Q + r - a % Q = (a / Q + 1) * Q + r := by
          have : (a / Q + 1) * Q = (a / Q) * Q + Q := by ring
          omega
        rw [hmeq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
    · intro m _; exact hg_mod m
  set K := M / Q + 1
  have hM_le : M ≤ K * Q := by
    have h1 := Nat.div_add_mod M Q
    have h2 : M % Q < Q := Nat.mod_lt M hQ
    have h3 : K * Q = Q * (M / Q) + Q := by simp only [K]; ring
    omega
  have hsub : Finset.Ico M₁ (M₁ + M) ⊆ Finset.Ico M₁ (M₁ + K * Q) := by
    intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
  have hle1 : ∑ m ∈ Finset.Ico M₁ (M₁ + M), g m ≤ ∑ m ∈ Finset.Ico M₁ (M₁ + K * Q), g m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hg_nn m
  have hK_eq : ∀ k : ℕ, ∑ m ∈ Finset.Ico M₁ (M₁ + k * Q), g m = (k : ℝ) * ∑ m₀ ∈ range Q, g m₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsp : Finset.Ico M₁ (M₁ + (k + 1) * Q) =
          Finset.Ico M₁ (M₁ + k * Q) ∪ Finset.Ico (M₁ + k * Q) (M₁ + k * Q + Q) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ico]
        have : (k + 1) * Q = k * Q + Q := by ring
        omega
      have hdisj : Disjoint (Finset.Ico M₁ (M₁ + k * Q)) (Finset.Ico (M₁ + k * Q) (M₁ + k * Q + Q)) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdisj, ih, hblock (M₁ + k * Q), Nat.cast_add, Nat.cast_one]
      ring
  rw [hK_eq K] at hle1
  exact hle1


-- Single-divisor coset double-sum bound for multiplicative shifts (no factor of 2!)
lemma coset_double_sum_mul_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam N r d : ℕ}
    (hN : 1 ≤ N) (hNQ : N ≤ q ^ lam) (hr : 1 ≤ r) (hd : 1 ≤ d) (hdQ : d ∣ q ^ lam)
    {C₂ η₂ : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂)
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
      ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
        mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) ≤
      10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 *
        ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
  intro Q
  have hQpos : 0 < Q := pow_pos (by omega) lam
  have hQ1 : 1 ≤ Q := hQpos
  -- Step 1: Group h ∈ range Q by residue c = h % d ∈ range d and apply Cauchy-Schwarz on each coset
  have hgroup :
      ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
          mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) ≤
      (Q : ℝ) * ∑ c ∈ range d,
        mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 := by
    have hfib :
        ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
            mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
        ∑ c ∈ range d,
          (d : ℝ) * mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
            (∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖) ^ 2 := by
      have hpart :
          ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
          ∑ c ∈ range d, ∑ h ∈ (range Q).filter (fun x => x % d = c),
            ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun h => h % d)
          (fun h _ => Finset.mem_range.mpr (Nat.mod_lt h (by omega))) _).symm
      rw [hpart]
      refine Finset.sum_congr rfl fun c hc => ?_
      set C_c := (range Q).filter (fun x => x % d = c)
      have hinner : ∀ h ∈ C_c,
          ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
          (d : ℝ) * mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
            (‖fHat q α lam (h : ℤ)‖ * ∑ k ∈ C_c, ‖fHat q α lam (k : ℤ)‖) := by
        intro h hh
        have hhd : h % d = c := (Finset.mem_filter.mp hh).2
        have hfilt_eq : (range Q).filter (fun k => k % d = h % d) = C_c := by
          simp only [C_c, hhd]
        have hmct_eq : mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) =
            mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) := by
          have hdm_eq : distMod d ((h : ℤ) * (r : ℤ)) = distMod d ((c : ℤ) * (r : ℤ)) := by
            unfold distMod
            have hmod : ((h : ℤ) * (r : ℤ)) % (d : ℤ) = ((c : ℤ) * (r : ℤ)) % (d : ℤ) := by
              have h1 : (h : ℤ) % (d : ℤ) = (c : ℤ) % (d : ℤ) := by
                rw [← Int.natCast_emod, ← Int.natCast_emod, hhd,
                  Nat.mod_eq_of_lt (Finset.mem_range.mp hc)]
              rw [Int.mul_emod, h1, ← Int.mul_emod]
            rw [hmod]
          unfold mainCosetTerm
          rw [hdm_eq]
        rw [hfilt_eq, hmct_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    set C_c := (range Q).filter (fun x => x % d = c)
    have hcard : C_c.card ≤ Q / d := by
      have hsub : C_c ⊆ (range (Q / d)).image (fun j => j * d + c) := by
        intro x hx
        simp only [C_c, Finset.mem_filter, Finset.mem_range] at hx
        refine Finset.mem_image.mpr ⟨x / d, Finset.mem_range.mpr ?_, ?_⟩
        · have hQ_eq : Q = d * (Q / d) := (Nat.mul_div_cancel' hdQ).symm
          exact Nat.div_lt_of_lt_mul (by rw [← hQ_eq]; exact hx.1)
        · have hdm := Nat.div_add_mod x d
          rw [hx.2] at hdm; linarith
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    have hcs := sq_sum_le_card_mul_sum_sq (s := C_c) (f := fun h => ‖fHat q α lam (h : ℤ)‖)
    have hd_card : (d : ℝ) * (C_c.card : ℝ) ≤ (Q : ℝ) := by
      have h1 : d * C_c.card ≤ Q := by
        calc d * C_c.card ≤ d * (Q / d) := Nat.mul_le_mul_left d hcard
          _ = Q := Nat.mul_div_cancel' hdQ
      exact_mod_cast h1
    have hsum_nn : 0 ≤ ∑ h ∈ C_c, ‖fHat q α lam (h : ℤ)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmct_nn : 0 ≤ mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) := mainCosetTerm_nonneg Q N d _
    calc (d : ℝ) * mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) * (∑ h ∈ C_c, ‖fHat q α lam (h : ℤ)‖) ^ 2
        ≤ (d : ℝ) * mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
            ((C_c.card : ℝ) * ∑ h ∈ C_c, ‖fHat q α lam (h : ℤ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg (Nat.cast_nonneg d) hmct_nn)
      _ = ((d : ℝ) * (C_c.card : ℝ)) *
            (mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) * ∑ h ∈ C_c, ‖fHat q α lam (h : ℤ)‖ ^ 2) := by ring
      _ ≤ (Q : ℝ) * (mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) * ∑ h ∈ C_c, ‖fHat q α lam (h : ℤ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hd_card (mul_nonneg hmct_nn hsum_nn)
  -- Step 2: Dyadic decomposition of mainCosetTerm Q N d (c * r) and coset L2 bound
  set T₀ := Q / (2 * N) + 1
  set J := Nat.log 2 (Q + 1) + 1
  set v := Nat.gcd r d
  set w := d / v
  have hv_dvd_r : v ∣ r := Nat.gcd_dvd_left r d
  have hv_dvd_d : v ∣ d := Nat.gcd_dvd_right r d
  have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hv_dvd_d (by omega)
  have hv_le_r : v ≤ r := Nat.le_of_dvd (by omega) hv_dvd_r
  have hd_eq : d = v * w := (Nat.mul_div_cancel' hv_dvd_d).symm
  have hw_dvd_d : w ∣ d := ⟨v, by linarith⟩
  have hw_dvd_Q : w ∣ Q := dvd_trans hw_dvd_d hdQ
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_eq; omega)
  set r' := r / v
  have hr_eq : r = v * r' := (Nat.mul_div_cancel' hv_dvd_r).symm
  have hcop_rw : Nat.Coprime r' w := by
    have h1 : Nat.gcd (v * r') (v * w) = v * Nat.gcd r' w := Nat.gcd_mul_left v r' w
    rw [← hr_eq, ← hd_eq] at h1
    change v = v * Nat.gcd r' w at h1
    nlinarith
  let hsOf : ℤ → ℕ := fun s => ((Nat.gcdA r' w * (s / (v : ℤ))) % (w : ℤ)).toNat
  have hsol_w : ∀ (c : ℕ) (s : ℤ), (d : ℤ) ∣ ((c : ℤ) * (r : ℤ) - s) →
      (v : ℤ) ∣ s ∧ c % w = hsOf s % w := by
    intro c s hdvd
    have hv_dvd_s : (v : ℤ) ∣ s := by
      have hv_d : (v : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hv_dvd_d
      have hv_cr : (v : ℤ) ∣ ((c : ℤ) * (r : ℤ)) :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hv_dvd_r) (c : ℤ)
      have hs_eq : s = (c : ℤ) * (r : ℤ) - ((c : ℤ) * (r : ℤ) - s) := by ring
      rw [hs_eq]
      exact dvd_sub hv_cr (dvd_trans hv_d hdvd)
    refine ⟨hv_dvd_s, ?_⟩
    set s' : ℤ := s / (v : ℤ)
    have hs_eq : s = (v : ℤ) * s' := (Int.mul_ediv_cancel' hv_dvd_s).symm
    have hw_dvd_rs : (w : ℤ) ∣ ((r' : ℤ) * (c : ℤ) - s') := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hvZ : (v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrZ : (r : ℤ) = (v : ℤ) * (r' : ℤ) := by exact_mod_cast hr_eq
      have hdZ : (d : ℤ) = (v : ℤ) * (w : ℤ) := by exact_mod_cast hd_eq
      have h1 : (v : ℤ) * ((r' : ℤ) * (c : ℤ) - s') = (v : ℤ) * ((w : ℤ) * t) := by
        calc (v : ℤ) * ((r' : ℤ) * (c : ℤ) - s')
            = (c : ℤ) * ((v : ℤ) * (r' : ℤ)) - (v : ℤ) * s' := by ring
          _ = (c : ℤ) * (r : ℤ) - s := by rw [← hrZ, ← hs_eq]
          _ = (d : ℤ) * t := ht
          _ = (v : ℤ) * ((w : ℤ) * t) := by rw [hdZ]; ring
      exact mul_left_cancel₀ hvZ h1
    have hbez : (r' : ℤ) * Nat.gcdA r' w + (w : ℤ) * Nat.gcdB r' w = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab r' w
      rw [hcop_rw.gcd_eq_one, Nat.cast_one] at h1; linarith
    have hwZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw1
    have hhsZ : (hsOf s : ℤ) = (Nat.gcdA r' w * s') % (w : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hwZ))
    have hdvd_c : (w : ℤ) ∣ ((c : ℤ) - (hsOf s : ℤ)) := by
      have hm1 : (r' : ℤ) * (c : ℤ) ≡ s' [ZMOD (w : ℤ)] := (Int.modEq_iff_dvd.mpr hw_dvd_rs).symm
      have hm2 := hm1.mul_left (Nat.gcdA r' w)
      have hm3 : (c : ℤ) ≡ Nat.gcdA r' w * ((r' : ℤ) * (c : ℤ)) [ZMOD (w : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-Nat.gcdB r' w * (c : ℤ), ?_⟩
        nlinarith
      have hm4 : Nat.gcdA r' w * s' ≡ (hsOf s : ℤ) [ZMOD (w : ℤ)] := by
        rw [hhsZ]; exact (Int.mod_modEq _ _).symm
      exact Int.modEq_iff_dvd.mp ((hm3.trans hm2).trans hm4).symm
    have hmodZ : (hsOf s : ℤ) % (w : ℤ) = (c : ℤ) % (w : ℤ) := Int.modEq_iff_dvd.mpr hdvd_c
    have hmodN : ((hsOf s % w : ℕ) : ℤ) = ((c % w : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hmodZ
    exact (Nat.cast_inj.mp hmodN).symm
  have hw_ge : (d : ℝ) / (r : ℝ) ≤ (w : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < r)]
    have hdR : (d : ℝ) = (v : ℝ) * (w : ℝ) := by exact_mod_cast hd_eq
    have hvrR : (v : ℝ) ≤ (r : ℝ) := by exact_mod_cast hv_le_r
    nlinarith only [hdR, hvrR, show (0 : ℝ) ≤ w by positivity]
  have hrpow_w : (w : ℝ) ^ (-η₂) ≤ ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
    have hbase_pos : 0 < (d : ℝ) / (r : ℝ) := by positivity
    rw [Real.rpow_neg (Nat.cast_nonneg w), Real.rpow_neg (le_of_lt hbase_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos η₂)
      (Real.rpow_le_rpow (le_of_lt hbase_pos) hw_ge (le_of_lt hη₂))
  -- Step 3: Bound each dyadic level j ∈ range (J + 1)
  have hj_bound : ∀ j ∈ range (J + 1),
      ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) *
        ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) ≤
      10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
    intro j _
    set S := 2 ^ j * T₀
    set goodS := (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)
    have hby_s :
        ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ S then
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) ≤
        ∑ s ∈ goodS,
          ∑ h ∈ (range Q).filter (fun x => x % w = hsOf s % w), ‖fHat q α lam (h : ℤ)‖ ^ 2 := by
      have hpt : ∀ c ∈ range d,
          (if distMod d ((c : ℤ) * (r : ℤ)) ≤ S then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) ≤
          ∑ s ∈ goodS, (if c % w = hsOf s % w then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) := by
        intro c _
        have hnn : 0 ≤ ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        split_ifs with hcond
        · rcases distMod_le_iff_exists_dvd (by omega : 0 < d) ((c : ℤ) * (r : ℤ)) hcond with ⟨s₀, hs₀_mem, hs₀_dvd⟩
          rcases hsol_w c s₀ hs₀_dvd with ⟨hv_s₀, hcw⟩
          have hs₀_good : s₀ ∈ goodS := Finset.mem_filter.mpr ⟨hs₀_mem, hv_s₀⟩
          have hsingle := Finset.single_le_sum
            (f := fun s => if c % w = hsOf s % w then
              ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0)
            (fun _ _ => by split_ifs <;> linarith) hs₀_good
          simpa only [hcw, ite_true] using hsingle
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
      calc _ ≤ ∑ c ∈ range d, ∑ s ∈ goodS, (if c % w = hsOf s % w then
                ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) :=
              Finset.sum_le_sum hpt
        _ = ∑ s ∈ goodS, ∑ c ∈ range d, (if c % w = hsOf s % w then
              ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              have hre : ∀ c ∈ range d,
                  (if c % w = hsOf s % w then
                    ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) =
                  ∑ h ∈ range Q,
                    if h % d = c ∧ c % w = hsOf s % w then ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0 := by
                intro c _
                rw [Finset.sum_filter]
                by_cases hcw : c % w = hsOf s % w
                · simp [hcw]
                · simp [hcw]
              rw [Finset.sum_congr rfl hre, Finset.sum_comm, Finset.sum_filter]
              refine Finset.sum_congr rfl fun h _ => ?_
              have hmd_lt : h % d ∈ range d := Finset.mem_range.mpr (Nat.mod_lt h (by omega))
              rw [Finset.sum_eq_single (h % d)]
              · have hmod_mod : (h % d) % w = h % w := Nat.mod_mod_of_dvd h hw_dvd_d
                rw [hmod_mod]; simp
              · intro c _ hne; simp [Ne.symm hne]
              · intro hnot; exact (hnot hmd_lt).elim
    have hsum_s :
        ∑ s ∈ goodS, ∑ h ∈ (range Q).filter (fun x => x % w = hsOf s % w), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
        (2 * (S : ℝ) / (v : ℝ) + 1) * (C₂ * (w : ℝ) ^ (-η₂)) := by
      have hfac_nn : 0 ≤ C₂ * (w : ℝ) ^ (-η₂) := mul_nonneg hC₂ (Real.rpow_nonneg (Nat.cast_nonneg w) _)
      calc _ ≤ ∑ _s ∈ goodS, (C₂ * (w : ℝ) ^ (-η₂)) :=
              Finset.sum_le_sum fun s _ => hL2 w (hsOf s) hw_dvd_Q hw1
        _ = (goodS.card : ℝ) * (C₂ * (w : ℝ) ^ (-η₂)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (card_Icc_dvd_le S hv1) hfac_nn
    have hcoef : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ) + 1) ≤ 10 * (Q : ℝ) := by
      have hNT0 : (N : ℝ) * (T₀ : ℝ) ≤ 2 * (Q : ℝ) := by
        have h1 : N * (Q / (2 * N)) ≤ Q := by
          have := Nat.mul_div_le Q (2 * N); nlinarith
        have h2 : N * T₀ ≤ 2 * Q := by
          change N * (Q / (2 * N) + 1) ≤ 2 * Q; rw [mul_add, mul_one]; omega
        exact_mod_cast h2
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
      have hSR : (S : ℝ) = (2 : ℝ) ^ j * (T₀ : ℝ) := by simp only [S, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpart1 : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ)) ≤ 8 * (Q : ℝ) := by
        have heq : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ)) =
            4 * ((N : ℝ) * (T₀ : ℝ)) / (v : ℝ) := by
          rw [hSR]; field_simp [ne_of_gt h2j_pos, show (v : ℝ) ≠ 0 by positivity]; ring
        rw [heq]
        calc 4 * ((N : ℝ) * (T₀ : ℝ)) / (v : ℝ)
            ≤ 4 * ((N : ℝ) * (T₀ : ℝ)) := div_le_self (by positivity) hv_ge1
          _ ≤ 4 * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hNT0 (by norm_num)
          _ = 8 * (Q : ℝ) := by ring
      have hpart2 : ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) ≤ 2 * (Q : ℝ) := by
        have hN_le_Q : (N : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hNQ
        calc (2 * (N : ℝ)) / ((2 : ℝ) ^ j)
            ≤ 2 * (N : ℝ) := div_le_self (by positivity) h2j_ge1
          _ ≤ 2 * (Q : ℝ) := by linarith
      linarith
    have hfac_nn : 0 ≤ C₂ * (w : ℝ) ^ (-η₂) := mul_nonneg hC₂ (Real.rpow_nonneg (Nat.cast_nonneg w) _)
    calc ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) *
          ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ S then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0)
        ≤ ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * ((2 * (S : ℝ) / (v : ℝ) + 1) * (C₂ * (w : ℝ) ^ (-η₂))) :=
          mul_le_mul_of_nonneg_left (le_trans hby_s hsum_s) (by positivity)
      _ = (((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) * (2 * (S : ℝ) / (v : ℝ) + 1)) * (C₂ * (w : ℝ) ^ (-η₂)) := by ring
      _ ≤ (10 * (Q : ℝ)) * (C₂ * (w : ℝ) ^ (-η₂)) := mul_le_mul_of_nonneg_right hcoef hfac_nn
      _ ≤ (10 * (Q : ℝ)) * (C₂ * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_w hC₂) (by positivity)
      _ = 10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by ring
  -- Step 4: Combine Steps 1 and 3
  have hdyad_sum :
      ∑ c ∈ range d, mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
        ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
      10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
    have h1 :
        ∑ c ∈ range d, mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
          ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
        ∑ j ∈ range (J + 1), ((2 * (N : ℝ)) / ((2 : ℝ) ^ j)) *
          ∑ c ∈ range d, (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 else 0) := by
      have hpt : ∀ c ∈ range d,
          mainCosetTerm Q N d ((c : ℤ) * (r : ℤ)) *
            ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 ≤
          ∑ j ∈ range (J + 1),
            (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then (2 * (N : ℝ)) / ((2 : ℝ) ^ j) else 0) *
              ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 := by
        intro c _
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (dyadic_mainCosetTerm_bound hQ1 hN hd hdQ ((c : ℤ) * (r : ℤ)))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc _ ≤ ∑ c ∈ range d, ∑ j ∈ range (J + 1),
                (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then (2 * (N : ℝ)) / ((2 : ℝ) ^ j) else 0) *
                  ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 :=
              Finset.sum_le_sum hpt
        _ = ∑ j ∈ range (J + 1), ∑ c ∈ range d,
              (if distMod d ((c : ℤ) * (r : ℤ)) ≤ 2 ^ j * T₀ then (2 * (N : ℝ)) / ((2 : ℝ) ^ j) else 0) *
                ∑ h ∈ (range Q).filter (fun x => x % d = c), ‖fHat q α lam (h : ℤ)‖ ^ 2 :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    calc _ ≤ ∑ _j ∈ range (J + 1), (10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) :=
            le_trans h1 (Finset.sum_le_sum hj_bound)
      _ = ((J + 1 : ℕ) : ℝ) * (10 * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by
            have hJ1 : J + 1 = Nat.log 2 (Q + 1) + 2 := by omega
            rw [hJ1]; ring
  calc _ ≤ (Q : ℝ) * (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) * ((d : ℝ) / (r : ℝ)) ^ (-η₂)) :=
          le_trans hgroup (mul_le_mul_of_nonneg_left hdyad_sum (Nat.cast_nonneg Q))
    _ = 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * ((d : ℝ) / (r : ℝ)) ^ (-η₂) := by ring


-- Full linearized multiplicative shift sum bound for truncated digit function fTrunc
lemma linearized_mul_shift_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {lam M₁ M N₁ N r : ℕ}
    (hN : 1 ≤ N) (hNQ : N ≤ q ^ lam) (hr : 1 ≤ r)
    {δ₁ C₂ η₂ D : ℝ} (hC₂ : 0 ≤ C₂) (hη₂ : 0 < η₂) (hD : 0 < D)
    (hL1 : ∑ h ∈ range (q ^ lam), ‖fHat q α lam (h : ℤ)‖ ≤
      (q : ℝ) * ((q ^ lam : ℕ) : ℝ) ^ ((1 - δ₁) / 2))
    (hL2 : ∀ (w h₀ : ℕ), w ∣ q ^ lam → 1 ≤ w →
      ∑ x ∈ (range (q ^ lam)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α lam (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂)) :
    let Q := q ^ lam
    let K_Q := M / Q + 1
    ∑ m ∈ Finset.Ico M₁ (M₁ + M),
      ‖∑ n ∈ Finset.Ico N₁ (N₁ + N),
        fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤
      (K_Q : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
      (K_Q : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂)) := by
  intro Q K_Q
  set I_M := Finset.Ico M₁ (M₁ + M)
  set I_N := Finset.Ico N₁ (N₁ + N)
  have hQpos : 0 < Q := pow_pos (by omega) lam
  have hQ1 : 1 ≤ Q := hQpos
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  -- Step 1: Fourier expansion and shift I_N to range N
  have hexpand : ∀ m ∈ I_M,
      ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
            (n' : ℝ) / (Q : ℝ))‖ := by
    intro m _
    have heq : ∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n)) =
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
            ∑ n ∈ I_N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n : ℝ) / (Q : ℝ)) := by
      have hpt : ∀ n ∈ I_N,
          fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n)) =
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
              eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (n : ℝ) / (Q : ℝ)) := by
        intro n _
        rw [fTrunc_eq_sum_fHat hq α lam ((m + r) * n), fTrunc_eq_sum_fHat hq α lam (m * n),
          star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul, star_eAdd]
        have he : eAdd ((h : ℝ) * (((m + r) * n : ℕ) : ℝ) / ((q : ℝ) ^ lam)) *
            eAdd (-((k : ℝ) * ((m * n : ℕ) : ℝ) / ((q : ℝ) ^ lam))) =
            eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n : ℝ) / (Q : ℝ)) := by
          rw [← eAdd_add]; refine congrArg eAdd ?_
          have hQR : (Q : ℝ) = (q : ℝ) ^ lam := by simp only [Q, Nat.cast_pow]
          rw [hQR]; push_cast; ring
        rw [← he]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [heq]
    calc _ ≤ ∑ h ∈ range Q, ‖∑ k ∈ range Q, fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
              ∑ n ∈ I_N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (n : ℝ) / (Q : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ range Q, ∑ k ∈ range Q,
            ‖fHat q α lam (h : ℤ) * star (fHat q α lam (k : ℤ)) *
              ∑ n ∈ I_N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
                (n : ℝ) / (Q : ℝ))‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ = _ := by
            refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_mul, norm_star]
            refine congrArg (fun x => ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * x) ?_
            set C : ℝ := ((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ)
            have hsh : ∑ n ∈ I_N, eAdd (C * (n : ℝ) / (Q : ℝ)) =
                eAdd (C * (N₁ : ℝ) / (Q : ℝ)) * ∑ n' ∈ range N, eAdd (C * (n' : ℝ) / (Q : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun n _ => n - N₁) ?_ ?_ ?_ ?_
              · intro n hn; simp only [I_N, Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
              · intro a ha b hb hab; simp only [I_N, Finset.mem_Ico] at ha hb; omega
              · intro n' hn'; simp only [Finset.mem_range] at hn'
                exact ⟨N₁ + n', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn; simp only [I_N, Finset.mem_Ico] at hn
                rw [← eAdd_add]; refine congrArg eAdd ?_
                have hneq : n = N₁ + (n - N₁) := by omega
                conv_lhs => rw [hneq]
                push_cast; ring
            rw [hsh, norm_mul, norm_eAdd, one_mul]
  -- Step 2: Sum over m ∈ I_M using periodicity mod Q and linear_coset_sum_bound
  have hsum_m :
      ∑ m ∈ I_M, ‖∑ n ∈ I_N, fTrunc q α lam ((m + r) * n) * star (fTrunc q α lam (m * n))‖ ≤
      (K_Q : ℝ) * ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)) +
            (Q : ℝ) * (3 + Real.log (Q : ℝ))) := by
    have h1 := Finset.sum_le_sum hexpand
    rw [Finset.sum_comm] at h1
    have h2 : ∑ h ∈ range Q, ∑ m ∈ I_M, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
            ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n' : ℝ) / (Q : ℝ))‖ =
        ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
            ∑ m ∈ I_M, ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
              (n' : ℝ) / (Q : ℝ))‖ := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [h2] at h1
    refine le_trans h1 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hper : ∀ m,
        ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * ((m + Q : ℕ) : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
          (n' : ℝ) / (Q : ℝ))‖ =
        ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
          (n' : ℝ) / (Q : ℝ))‖ := by
      intro m
      refine congrArg norm (Finset.sum_congr rfl fun n' _ => ?_)
      have harg : (((((h : ℤ) - (k : ℤ)) * ((m + Q : ℕ) : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
            (n' : ℝ) / (Q : ℝ)) =
          (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) * (n' : ℝ) / (Q : ℝ)) +
            ((((h : ℤ) - (k : ℤ)) * (n' : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hQne]; ring
      rw [harg, eAdd_add_int]
    have hm_le := sum_Ico_periodic_le (M₁ := M₁) (M := M) hQpos
      (fun m => ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
        (n' : ℝ) / (Q : ℝ))‖) (fun _ => norm_nonneg _) hper
    have hlin := linear_coset_sum_bound hQ1 hN ((h : ℤ) - (k : ℤ)) ((h : ℤ) * (r : ℤ))
    have hcomb : ∑ m ∈ I_M, ‖∑ n' ∈ range N, eAdd (((((h : ℤ) - (k : ℤ)) * (m : ℤ) + (h : ℤ) * (r : ℤ) : ℤ) : ℝ) *
          (n' : ℝ) / (Q : ℝ))‖ ≤
        (K_Q : ℝ) * ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
          mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)) +
          (Q : ℝ) * (3 + Real.log (Q : ℝ))) :=
      le_trans hm_le (mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg K_Q))
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (norm_nonneg (fHat q α lam (h : ℤ))) (norm_nonneg (fHat q α lam (k : ℤ))))
    linarith
  -- Step 3: Split inner sum into error term + small gcd (≤ D) + large gcd (> D)
  have hL1_sq : (∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖) ^ 2 ≤ (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hL1 2
    have hrhs : ((q : ℝ) * (Q : ℝ) ^ ((1 - δ₁) / 2)) ^ 2 = (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
      rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ ((1 - δ₁) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg Q)]
      congr 2; push_cast; ring
    rwa [hrhs] at hsq
  have herr_sum :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) ≤
      (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) := by
    have hfac : ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ))) =
        ((Q : ℝ) * (3 + Real.log (Q : ℝ))) * (∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfac]
    have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
    have h1 := mul_le_mul_of_nonneg_left hL1_sq (by positivity : (0 : ℝ) ≤ (Q : ℝ) * (3 + Real.log (Q : ℝ)))
    linarith
  have hmain_split :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ))) ≤
      D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
      ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂)) := by
    have hpt_le : ∀ h ∈ range Q, ∀ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ))) ≤
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) +
        ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
          if k % d = h % d then
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ))
          else 0 := by
      intro h _ k _
      set d₀ := Int.gcd ((h : ℤ) - (k : ℤ)) Q
      have hterm_nn : ∀ d : ℕ, 0 ≤ if k % d = h % d then
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
            mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0 := by
        intro d; split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg d))
            (mainCosetTerm_nonneg Q N d _)
        · exact le_refl 0
      by_cases hdle : (d₀ : ℝ) ≤ D
      · have h1 : (d₀ : ℝ) * mainCosetTerm Q N d₀ ((h : ℤ) * (r : ℤ)) ≤ D * (N : ℝ) :=
          mul_le_mul hdle (mainCosetTerm_le_M Q N d₀ _) (mainCosetTerm_nonneg Q N d₀ _) (le_of_lt hD)
        have h2 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (norm_nonneg (fHat q α lam (h : ℤ))) (norm_nonneg (fHat q α lam (k : ℤ))))
        have h3 : 0 ≤ ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
            if k % d = h % d then
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0 :=
          Finset.sum_nonneg fun d _ => hterm_nn d
        linarith
      · push_neg at hdle
        have hd0_dvd_Q : d₀ ∣ Q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right ((h : ℤ) - (k : ℤ)) Q)
        have hd0_mem : d₀ ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd0_dvd_Q, Nat.ne_of_gt hQpos⟩, hdle⟩
        have hmod_eq : k % d₀ = h % d₀ := by
          have hdvd : (d₀ : ℤ) ∣ ((h : ℤ) - (k : ℤ)) := Int.gcd_dvd_left ((h : ℤ) - (k : ℤ)) Q
          have hmodZ : (k : ℤ) % (d₀ : ℤ) = (h : ℤ) % (d₀ : ℤ) := Int.modEq_iff_dvd.mpr hdvd
          have hmodN : ((k % d₀ : ℕ) : ℤ) = ((h % d₀ : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hmodZ
          exact Nat.cast_inj.mp hmodN
        have hsingle := Finset.single_le_sum (fun d _ => hterm_nn d) hd0_mem
        simp only [hmod_eq, ite_true] at hsingle
        have hnn_small : 0 ≤ ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) := by positivity
        linarith
    have hsum_pt := Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => hpt_le h hh k hk
    simp_rw [Finset.sum_add_distrib] at hsum_pt
    -- Small gcd part
    have hsmall : ∑ h ∈ range Q, ∑ k ∈ range Q,
          ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) ≤
        D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) := by
      have hfac : ∑ h ∈ range Q, ∑ k ∈ range Q,
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (D * (N : ℝ)) =
          (D * (N : ℝ)) * (∑ h ∈ range Q, ‖fHat q α lam (h : ℤ)‖) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hfac]
      have h1 := mul_le_mul_of_nonneg_left hL1_sq (by positivity : (0 : ℝ) ≤ D * (N : ℝ))
      linarith
    -- Large gcd part
    have hlarge : ∑ h ∈ range Q, ∑ k ∈ range Q,
          ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
            (if k % d = h % d then
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0) ≤
        ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂)) := by
      have hswap :
          ∑ h ∈ range Q, ∑ k ∈ range Q,
            ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
              (if k % d = h % d then
                ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                  mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0) =
          ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
            ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
              ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) := by
        have h1 : ∀ h ∈ range Q,
            ∑ k ∈ range Q, ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
              (if k % d = h % d then
                ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                  mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) else 0) =
            ∑ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
              ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
                ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
                  mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) := by
          intro h _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      rw [hswap]
      have hterm_bd : ∀ d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
          ∑ h ∈ range Q, ∑ k ∈ (range Q).filter (fun k => k % d = h % d),
            ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * (d : ℝ) *
              mainCosetTerm Q N d ((h : ℤ) * (r : ℤ)) ≤
          10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂) := by
        intro d hd_mem
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd_mem
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_mem.1.1 hQpos
        have hcd := coset_double_sum_mul_bound hq α hN hNQ hr hd1 hd_mem.1.1 hC₂ hη₂ hL2
        have hrpow_le : ((d : ℝ) / (r : ℝ)) ^ (-η₂) ≤ (D / (r : ℝ)) ^ (-η₂) := by
          have hpos : 0 < D / (r : ℝ) := by positivity
          have hle : D / (r : ℝ) ≤ (d : ℝ) / (r : ℝ) :=
            div_le_div_of_nonneg_right (le_of_lt hd_mem.2) (by positivity)
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hpos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos η₂)
            (Real.rpow_le_rpow (le_of_lt hpos) hle (le_of_lt hη₂))
        exact le_trans hcd (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
      have hcard_le : ((Q.divisors.filter (fun d : ℕ => D < (d : ℝ))).card : ℝ) ≤ ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) := by
        have h1 : (Q.divisors.filter (fun d : ℕ => D < (d : ℝ))).card ≤ (lam * q + 1) ^ (q + 1) :=
          le_trans (Finset.card_filter_le _ _) (divisors_pow_card_le hq lam)
        exact_mod_cast h1
      have hB_nn : 0 ≤ 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      calc _ ≤ ∑ _d ∈ Q.divisors.filter (fun d : ℕ => D < (d : ℝ)),
                (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂)) :=
              Finset.sum_le_sum hterm_bd
        _ = ((Q.divisors.filter (fun d : ℕ => D < (d : ℝ))).card : ℝ) *
              (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * C₂ * (Q : ℝ) ^ 2 * (D / (r : ℝ)) ^ (-η₂)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_le hB_nn
    linarith
  -- Combine Step 2 and Step 3
  have hdist :
      ∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)) +
            (Q : ℝ) * (3 + Real.log (Q : ℝ))) =
      (∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ *
          ((Int.gcd ((h : ℤ) - (k : ℤ)) Q : ℝ) *
            mainCosetTerm Q N (Int.gcd ((h : ℤ) - (k : ℤ)) Q) ((h : ℤ) * (r : ℤ)))) +
      (∑ h ∈ range Q, ∑ k ∈ range Q,
        ‖fHat q α lam (h : ℤ)‖ * ‖fHat q α lam (k : ℤ)‖ * ((Q : ℝ) * (3 + Real.log (Q : ℝ)))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hdist] at hsum_m
  have htot := add_le_add hmain_split herr_sum
  have hmul := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg K_Q)
  linarith

end

end BealDigitMR
