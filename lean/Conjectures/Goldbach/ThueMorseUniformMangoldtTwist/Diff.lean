import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Tools

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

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

end
end UniformTM
