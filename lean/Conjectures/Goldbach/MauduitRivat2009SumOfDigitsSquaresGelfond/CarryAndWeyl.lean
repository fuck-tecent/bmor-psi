import Mathlib
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.FourierDigits

open scoped BigOperators
open Finset

namespace MauduitRivat2009

noncomputable section

lemma van_der_corput_bound (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    {N R : ℕ} (hR1 : 1 ≤ R) (hRN : R ≤ N) :
    ‖∑ n ∈ range N, z n‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (R : ℝ) + 4 * (N : ℝ) * (R : ℝ) +
        (4 * (N : ℝ) / (R : ℝ)) *
          ∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N, z (n + r) * star (z n)‖ := by
  let w : ℤ → ℂ := fun k => if 0 ≤ k ∧ k < (N : ℤ) then z k.toNat else 0
  have hw_norm : ∀ k : ℤ, ‖w k‖ ≤ 1 := by
    intro k
    by_cases hk : 0 ≤ k ∧ k < (N : ℤ)
    · simp only [w, hk, and_self, ite_true]; exact hz _
    · simp [w, hk]
  have hshift_sum : (R : ℂ) * ∑ n ∈ range N, z n =
      ∑ m ∈ range (N + R), ∑ j ∈ range R, w ((m : ℤ) - (j : ℤ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ range R,
        ∑ m ∈ range (N + R), w ((m : ℤ) - (j : ℤ)) = ∑ n ∈ range N, z n := by
      intro j hj
      have hjlt : j < R := Finset.mem_range.mp hj
      have hsplit : range (N + R) = (range j) ∪ (Finset.Ico j (j + N)) ∪ (Finset.Ico (j + N) (N + R)) := by
        ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (range j) (Finset.Ico j (j + N)) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2; omega
      have hdisj2 : Disjoint (range j ∪ Finset.Ico j (j + N)) (Finset.Ico (j + N) (N + R)) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hm1 hm2; omega
      rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hz1 : ∑ m ∈ range j, w ((m : ℤ) - (j : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have : m < j := Finset.mem_range.mp hm
        have hneg : ¬ (0 ≤ (m : ℤ) - (j : ℤ) ∧ (m : ℤ) - (j : ℤ) < (N : ℤ)) := by omega
        simp only [w, if_neg hneg]
      have hz3 : ∑ m ∈ Finset.Ico (j + N) (N + R), w ((m : ℤ) - (j : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        simp only [Finset.mem_Ico] at hm
        have hge : ¬ (0 ≤ (m : ℤ) - (j : ℤ) ∧ (m : ℤ) - (j : ℤ) < (N : ℤ)) := by omega
        simp only [w, if_neg hge]
      rw [hz1, hz3, zero_add, add_zero]
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro n hn
        have hnlt : n < N := Finset.mem_range.mp hn
        refine ⟨j + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have hcond : 0 ≤ (m : ℤ) - (j : ℤ) ∧ (m : ℤ) - (j : ℤ) < (N : ℤ) := by omega
        have htoNat : ((m : ℤ) - (j : ℤ)).toNat = m - j := by omega
        simp only [w, if_pos hcond, htoNat]
    rw [Finset.sum_congr rfl hinner]
    simp
  have hCS : (R : ℝ) ^ 2 * ‖∑ n ∈ range N, z n‖ ^ 2 ≤
      ((N + R : ℕ) : ℝ) * ∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ ^ 2 := by
    have hnorm : (R : ℝ) * ‖∑ n ∈ range N, z n‖ =
        ‖∑ m ∈ range (N + R), ∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ := by
      rw [← hshift_sum, norm_mul, Complex.norm_natCast]
    have htri : ‖∑ m ∈ range (N + R), ∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ ≤
        ∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ := norm_sum_le _ _
    have hsq := sq_sum_le_card_mul_sum_sq (s := range (N + R))
      (f := fun m => ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖)
    simp only [Finset.card_range] at hsq
    have h1 : ((R : ℝ) * ‖∑ n ∈ range N, z n‖) ^ 2 ≤
        (∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖) ^ 2 := by
      rw [hnorm]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc (R : ℝ) ^ 2 * ‖∑ n ∈ range N, z n‖ ^ 2
        = ((R : ℝ) * ‖∑ n ∈ range N, z n‖) ^ 2 := by ring
      _ ≤ _ := le_trans h1 hsq
  -- Expand ∑ m, ‖∑ j, w (m - j)‖^2 into a complex double sum over j₁, j₂
  have hexpand :
      ∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ ^ 2 ≤
        ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
          ‖∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ)))‖ := by
    have hC :
        ((∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
          ∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ))) := by
      push_cast
      have hterm : ∀ m ∈ range (N + R),
          ((‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ : ℂ) ^ 2) =
          ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ))) := by
        intro m _
        have h1 : ((‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ : ℂ) ^ 2) =
            (∑ j₁ ∈ range R, w ((m : ℤ) - (j₁ : ℤ))) * star (∑ j₂ ∈ range R, w ((m : ℤ) - (j₂ : ℤ))) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
        rw [h1, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
    rw [← Complex.re_sum]
    exact Complex.re_le_norm _
  -- Evaluate each (j₁, j₂) inner m-sum
  have hpair_eq : ∀ j₁ ∈ range R, ∀ j₂ ∈ range R, j₁ ≤ j₂ →
      ‖∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ)))‖ ≤
        if j₁ = j₂ then (N : ℝ)
        else ‖∑ n ∈ range N, z (n + (j₂ - j₁)) * star (z n)‖ + (R : ℝ) := by
    intro j₁ hj₁ j₂ hj₂ hle
    have hj1lt : j₁ < R := Finset.mem_range.mp hj₁
    have hj2lt : j₂ < R := Finset.mem_range.mp hj₂
    split_ifs with heq
    · subst heq
      calc ‖∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₁ : ℤ)))‖
          ≤ ∑ m ∈ range (N + R), ‖w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₁ : ℤ)))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Ico j₁ (j₁ + N), (1 : ℝ) := by
            have hsub : ∀ m ∈ range (N + R), m ∉ Finset.Ico j₁ (j₁ + N) →
                ‖w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₁ : ℤ)))‖ = 0 := by
              intro m _ hm
              simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
              have hnot : ¬ (0 ≤ (m : ℤ) - (j₁ : ℤ) ∧ (m : ℤ) - (j₁ : ℤ) < (N : ℤ)) := by omega
              simp only [w, if_neg hnot, zero_mul, norm_zero]
            have hIco_sub : Finset.Ico j₁ (j₁ + N) ⊆ range (N + R) := by
              intro m hm; simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
            rw [← Finset.sum_subset hIco_sub hsub]
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, norm_star]
            nlinarith [hw_norm ((m : ℤ) - (j₁ : ℤ)), norm_nonneg (w ((m : ℤ) - (j₁ : ℤ)))]
        _ = (N : ℝ) := by simp
    · set r := j₂ - j₁
      have hr_lt : r < R := by omega
      have hsupport :
          ∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ))) =
          ∑ n ∈ range (N - r), z (n + r) * star (z n) := by
        have hIco_sub : Finset.Ico j₂ (j₁ + N) ⊆ range (N + R) := by
          intro m hm; simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
        have hzero : ∀ m ∈ range (N + R), m ∉ Finset.Ico j₂ (j₁ + N) →
            w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ))) = 0 := by
          intro m _ hm
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
          rcases hm with hlt | hge
          · have hnot : ¬ (0 ≤ (m : ℤ) - (j₂ : ℤ) ∧ (m : ℤ) - (j₂ : ℤ) < (N : ℤ)) := by omega
            simp only [w, if_neg hnot, star_zero, mul_zero]
          · have hnot : ¬ (0 ≤ (m : ℤ) - (j₁ : ℤ) ∧ (m : ℤ) - (j₁ : ℤ) < (N : ℤ)) := by omega
            simp only [w, if_neg hnot, zero_mul]
        rw [← Finset.sum_subset hIco_sub hzero]
        refine Finset.sum_bij (fun m _ => m - j₂) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ h12; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
        · intro n hn
          have hnlt : n < N - r := Finset.mem_range.mp hn
          refine ⟨j₂ + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          simp only [Finset.mem_Ico] at hm
          have hc1 : 0 ≤ (m : ℤ) - (j₁ : ℤ) ∧ (m : ℤ) - (j₁ : ℤ) < (N : ℤ) := by omega
          have hc2 : 0 ≤ (m : ℤ) - (j₂ : ℤ) ∧ (m : ℤ) - (j₂ : ℤ) < (N : ℤ) := by omega
          have ht1 : ((m : ℤ) - (j₁ : ℤ)).toNat = m - j₂ + r := by omega
          have ht2 : ((m : ℤ) - (j₂ : ℤ)).toNat = m - j₂ := by omega
          simp only [w, if_pos hc1, if_pos hc2, ht1, ht2]
      rw [hsupport]
      have htail :
          ∑ n ∈ range N, z (n + r) * star (z n) =
            (∑ n ∈ range (N - r), z (n + r) * star (z n)) +
              ∑ n ∈ Finset.Ico (N - r) N, z (n + r) * star (z n) := by
        have hsplit : range N = range (N - r) ∪ Finset.Ico (N - r) N := by
          ext n; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (range (N - r)) (Finset.Ico (N - r) N) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
      have hdiff : ∑ n ∈ range (N - r), z (n + r) * star (z n) =
          (∑ n ∈ range N, z (n + r) * star (z n)) -
            ∑ n ∈ Finset.Ico (N - r) N, z (n + r) * star (z n) := by
        rw [htail]; ring
      rw [hdiff]
      have htail_norm : ‖∑ n ∈ Finset.Ico (N - r) N, z (n + r) * star (z n)‖ ≤ (R : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.Ico (N - r) N, ‖z (n + r) * star (z n)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico (N - r) N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul, norm_star]
              nlinarith [hz (n + r), hz n, norm_nonneg (z (n + r)), norm_nonneg (z n)]
          _ = ((N - (N - r) : ℕ) : ℝ) := by simp
          _ ≤ (R : ℝ) := by exact_mod_cast (by omega : N - (N - r) ≤ R)
      calc ‖(∑ n ∈ range N, z (n + r) * star (z n)) -
              ∑ n ∈ Finset.Ico (N - r) N, z (n + r) * star (z n)‖
          ≤ ‖∑ n ∈ range N, z (n + r) * star (z n)‖ +
              ‖∑ n ∈ Finset.Ico (N - r) N, z (n + r) * star (z n)‖ := norm_sub_le _ _
        _ ≤ ‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ) := by linarith
  -- Sum over all pairs (j₁, j₂)
  have hdouble :
      ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
        ‖∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ)))‖ ≤
      (R : ℝ) * (N : ℝ) +
        2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ)) := by
    have hterm_all : ∀ j₁ ∈ range R, ∀ j₂ ∈ range R,
        ‖∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ)))‖ ≤
        (if j₁ = j₂ then (N : ℝ) else 0) +
        (if j₁ < j₂ then ‖∑ n ∈ range N, z (n + (j₂ - j₁)) * star (z n)‖ + (R : ℝ) else 0) +
        (if j₂ < j₁ then ‖∑ n ∈ range N, z (n + (j₁ - j₂)) * star (z n)‖ + (R : ℝ) else 0) := by
      intro j₁ hj₁ j₂ hj₂
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have h := hpair_eq j₁ hj₁ j₂ hj₂ (le_of_lt hlt)
        simp only [ne_of_lt hlt, ite_false, hlt, ite_true, not_lt.mpr (le_of_lt hlt), zero_add, add_zero] at h ⊢
        exact h
      · have h := hpair_eq j₁ hj₁ j₁ hj₁ le_rfl
        simp only [ite_true, lt_irrefl, ite_false, add_zero] at h ⊢
        exact h
      · have hsym :
            ‖∑ m ∈ range (N + R), w ((m : ℤ) - (j₁ : ℤ)) * star (w ((m : ℤ) - (j₂ : ℤ)))‖ =
            ‖∑ m ∈ range (N + R), w ((m : ℤ) - (j₂ : ℤ)) * star (w ((m : ℤ) - (j₁ : ℤ)))‖ := by
          rw [← norm_star, star_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [star_mul', star_star, mul_comm]
        rw [hsym]
        have h := hpair_eq j₂ hj₂ j₁ hj₁ (le_of_lt hgt)
        simp only [ne_of_lt hgt, ite_false, hgt, ite_true, not_lt.mpr (le_of_lt hgt),
          ne_of_gt hgt, zero_add] at h ⊢
        exact h
    have hsum_le := Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hterm_all j₁ hj₁ j₂ hj₂
    simp_rw [Finset.sum_add_distrib] at hsum_le
    have hdiag : ∑ j₁ ∈ range R, ∑ j₂ ∈ range R, (if j₁ = j₂ then (N : ℝ) else 0) = (R : ℝ) * (N : ℝ) := by
      have h1 : ∀ j₁ ∈ range R, ∑ j₂ ∈ range R, (if j₁ = j₂ then (N : ℝ) else 0) = (N : ℝ) := by
        intro j₁ hj₁; simp [hj₁]
      rw [Finset.sum_congr rfl h1]; simp
    have hupper :
        ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
          (if j₁ < j₂ then ‖∑ n ∈ range N, z (n + (j₂ - j₁)) * star (z n)‖ + (R : ℝ) else 0) ≤
        (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ)) := by
      have hinner : ∀ j₁ ∈ range R,
          ∑ j₂ ∈ range R,
            (if j₁ < j₂ then ‖∑ n ∈ range N, z (n + (j₂ - j₁)) * star (z n)‖ + (R : ℝ) else 0) ≤
          ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ)) := by
        intro j₁ hj₁
        rw [← Finset.sum_filter]
        have hbij :
            ∑ j₂ ∈ (range R).filter (fun j₂ => j₁ < j₂),
              (‖∑ n ∈ range N, z (n + (j₂ - j₁)) * star (z n)‖ + (R : ℝ)) =
            ∑ r ∈ Finset.Ico 1 (R - j₁), (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ)) := by
          refine Finset.sum_bij (fun j₂ _ => j₂ - j₁) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j₂ hj₂; simp only [Finset.mem_filter, Finset.mem_range] at hj₂
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
          · intro r hr; simp only [Finset.mem_Ico] at hr
            refine ⟨j₁ + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
        simp only [Finset.mem_Ico] at hr ⊢; omega
      calc _ ≤ ∑ _j₁ ∈ range R, ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = _ := by simp
    have hlower :
        ∑ j₁ ∈ range R, ∑ j₂ ∈ range R,
          (if j₂ < j₁ then ‖∑ n ∈ range N, z (n + (j₁ - j₂)) * star (z n)‖ + (R : ℝ) else 0) ≤
        (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ)) := by
      rw [Finset.sum_comm]
      exact hupper
    linarith
  have hRpos : (0 : ℝ) < R := by positivity
  have hNR_le : ((N + R : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : N + R ≤ 2 * N := by omega
    exact_mod_cast this
  have hsum_R : ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ)) ≤
      (∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N, z (n + r) * star (z n)‖) + (R : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hle : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Nat.sub_le R 1)
    nlinarith
  have hcomb : (R : ℝ) ^ 2 * ‖∑ n ∈ range N, z n‖ ^ 2 ≤
      2 * (N : ℝ) * ((R : ℝ) * (N : ℝ) + 2 * (R : ℝ) * (R : ℝ) ^ 2 +
        2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N, z (n + r) * star (z n)‖) := by
    have h1 := le_trans hexpand hdouble
    have hnn : 0 ≤ ∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ((N + R : ℕ) : ℝ) * ∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ ^ 2 ≤
        2 * (N : ℝ) * ((R : ℝ) * (N : ℝ) +
          2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ))) := by
      calc _ ≤ 2 * (N : ℝ) * ∑ m ∈ range (N + R), ‖∑ j ∈ range R, w ((m : ℤ) - (j : ℤ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hNR_le hnn
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (N : ℝ) * (2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, (‖∑ n ∈ range N, z (n + r) * star (z n)‖ + (R : ℝ))) ≤
        2 * (N : ℝ) * (2 * (R : ℝ) * ((∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N, z (n + r) * star (z n)‖) + (R : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_R (by positivity)) (by positivity)
    linarith [le_trans hCS h2, h3]
  have hRsq_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
  rw [show 2 * (N : ℝ) ^ 2 / (R : ℝ) + 4 * (N : ℝ) * (R : ℝ) +
      4 * (N : ℝ) / (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N, z (n + r) * star (z n)‖ =
    (2 * (N : ℝ) * ((R : ℝ) * (N : ℝ) + 2 * (R : ℝ) * (R : ℝ) ^ 2 +
      2 * (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N, z (n + r) * star (z n)‖)) / (R : ℝ) ^ 2 by
    field_simp [ne_of_gt hRpos]; ring]
  rw [le_div_iff₀ hRsq_pos]
  linarith

lemma sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < k := by positivity
        have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hdiv : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) =
            -Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div (ne_of_gt hkpos) (ne_of_gt hk1pos)]
          ring
        rw [hdiv]
        have hle := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hk1pos]; ring
        linarith
      linarith [ih hk1]

lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    ∑ h ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (h : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hs1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hfac : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by linarith
      have hle_sum : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ k))
        linarith
      have hpos_sum : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by
        linarith [Real.sqrt_nonneg (k : ℝ)]
      have hdiff_eq : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
        rw [eq_div_iff (ne_of_gt hpos_sum)]; exact hfac
      have hinv : 1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) :=
        one_div_le_one_div_of_le hpos_sum hle_sum
      linarith [show 2 * (1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))) =
        1 / Real.sqrt ((k + 1 : ℕ) : ℝ) by field_simp [ne_of_gt hs1]]
    linarith

lemma sum_inv_sqrt_le (H : ℕ) :
    ∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / Real.sqrt (h : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
  have hsub : Finset.Ico 1 H ⊆ Finset.Icc 1 H := by
    intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
  calc ∑ h ∈ Finset.Ico 1 H, (1 : ℝ) / Real.sqrt (h : ℝ)
      ≤ ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / Real.sqrt (h : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 * Real.sqrt (H : ℝ) := sum_inv_sqrt_Icc_le H

lemma weyl_quad_bound {Q₂ h N : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N) (hbound : 4 * h * N < Q₂) :
    ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ ^ 2 ≤
      (N : ℝ) + (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (2 * (h : ℝ)) := by
  have hQpos : 0 < Q₂ := by nlinarith
  have hQne : (Q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hhpos : (0 : ℝ) < h := by positivity
  set g : ℕ → ℂ := fun n => eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))
  have hsqC : ((‖∑ n ∈ range N, g n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ range N, ∑ n₂ ∈ range N, g n₁ * star (g n₂) := by
    have h1 : ((‖∑ n ∈ range N, g n‖ ^ 2 : ℝ) : ℂ) =
        (∑ n₁ ∈ range N, g n₁) * star (∑ n₂ ∈ range N, g n₂) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n₁ _ => Finset.mul_sum _ _ _
  have hre : ‖∑ n ∈ range N, g n‖ ^ 2 =
      (∑ n₁ ∈ range N, ∑ n₂ ∈ range N, (g n₁ * star (g n₂)).re) := by
    have h1 := congrArg Complex.re hsqC
    simpa only [Complex.ofReal_re, Complex.re_sum] using h1
  -- Split double sum into n₁ = n₂, n₁ > n₂ (d = n₁ - n₂), and n₁ < n₂ (d = n₂ - n₁)
  have hsplit :
      ∑ n₁ ∈ range N, ∑ n₂ ∈ range N, g n₁ * star (g n₂) =
        (N : ℂ) +
        (∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n)) +
        star (∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n)) := by
    have hterm : ∀ n₁ ∈ range N, ∀ n₂ ∈ range N,
        g n₁ * star (g n₂) =
          (if n₁ = n₂ then (1 : ℂ) else 0) +
          (if n₂ < n₁ then g n₁ * star (g n₂) else 0) +
          (if n₁ < n₂ then g n₁ * star (g n₂) else 0) := by
      intro n₁ _ n₂ _
      rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
      · simp only [ite_true, lt_irrefl, ite_false, add_zero]
        simp only [g, star_eAdd, ← eAdd_add, add_neg_cancel, eAdd_zero]
      · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
    rw [Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ => hterm n₁ hn₁ n₂ hn₂]
    simp_rw [Finset.sum_add_distrib]
    have hdiag : ∑ n₁ ∈ range N, ∑ n₂ ∈ range N, (if n₁ = n₂ then (1 : ℂ) else 0) = (N : ℂ) := by
      have h1 : ∀ n₁ ∈ range N, ∑ n₂ ∈ range N, (if n₁ = n₂ then (1 : ℂ) else 0) = (1 : ℂ) := by
        intro n₁ hn₁; simp [hn₁]
      rw [Finset.sum_congr rfl h1]; simp
    have hupper :
        ∑ n₁ ∈ range N, ∑ n₂ ∈ range N, (if n₂ < n₁ then g n₁ * star (g n₂) else 0) =
        ∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n) := by
      rw [Finset.sum_comm]
      have h1 : ∀ n ∈ range N,
          ∑ n₁ ∈ range N, (if n < n₁ then g n₁ * star (g n) else 0) =
          ∑ d ∈ Finset.Ico 1 N, (if n < N - d then g (n + d) * star (g n) else 0) := by
        intro n hn
        have hnlt : n < N := Finset.mem_range.mp hn
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun n₁ _ => n₁ - n) ?_ ?_ ?_ ?_
        · intro n₁ hn₁; simp only [Finset.mem_filter, Finset.mem_range] at hn₁
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
        · intro d hd; simp only [Finset.mem_filter, Finset.mem_Ico] at hd
          refine ⟨n + d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro n₁ hn₁; simp only [Finset.mem_filter, Finset.mem_range] at hn₁
          have : n + (n₁ - n) = n₁ := by omega
          rw [this]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Ico] at hd
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hlower :
        ∑ n₁ ∈ range N, ∑ n₂ ∈ range N, (if n₁ < n₂ then g n₁ * star (g n₂) else 0) =
        star (∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n)) := by
      rw [← hupper, star_sum]
      simp_rw [star_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      split_ifs
      · rw [star_mul', star_star, mul_comm]
      · simp
    rw [hdiag, hupper, hlower]
  have hnorm_le : ‖∑ n ∈ range N, g n‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ d ∈ Finset.Ico 1 N, ‖∑ n ∈ range (N - d), g (n + d) * star (g n)‖ := by
    have hre2 := congrArg Complex.re (hsqC.trans hsplit)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.natCast_re] at hre2
    have hst_re : (star (∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n))).re =
        (∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n)).re := by
      rw [Complex.star_def, Complex.conj_re]
    rw [hst_re] at hre2
    have hle1 : (∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n)).re ≤
        ‖∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n)‖ := Complex.re_le_norm _
    have hle2 : ‖∑ d ∈ Finset.Ico 1 N, ∑ n ∈ range (N - d), g (n + d) * star (g n)‖ ≤
        ∑ d ∈ Finset.Ico 1 N, ‖∑ n ∈ range (N - d), g (n + d) * star (g n)‖ := norm_sum_le _ _
    linarith
  have hd_bound : ∀ d ∈ Finset.Ico 1 N,
      ‖∑ n ∈ range (N - d), g (n + d) * star (g n)‖ ≤ (Q₂ : ℝ) / (4 * (h : ℝ) * (d : ℝ)) := by
    intro d hd
    simp only [Finset.mem_Ico] at hd
    have hfact :
        ∑ n ∈ range (N - d), g (n + d) * star (g n) =
        eAdd ((h : ℝ) * ((d ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) *
          ∑ n ∈ range (N - d), eAdd ((n : ℝ) * (2 * (h : ℝ) * (d : ℝ) / (Q₂ : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [g, star_eAdd, ← eAdd_add]
      refine congrArg eAdd ?_
      push_cast
      field_simp [hQne]
      ring
    rw [hfact, norm_mul, norm_eAdd, one_mul]
    set x : ℝ := 2 * (h : ℝ) * (d : ℝ) / (Q₂ : ℝ)
    have hx_pos : 0 < x := by
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    have hx_lt_half : x < 1 / 2 := by
      have h4hd : 4 * (h : ℝ) * (d : ℝ) < (Q₂ : ℝ) := by
        have hnat : 4 * h * d < Q₂ := by nlinarith
        exact_mod_cast hnat
      have hQposR : (0 : ℝ) < Q₂ := by positivity
      simp only [x]
      rw [div_lt_div_iff₀ hQposR (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hdist : distInt x = x := by
      have hround0 : round x = 0 := by
        rw [round_eq]
        have : Int.floor (x + 1 / 2) = 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        simpa using this
      simp only [distInt, hround0, Int.cast_zero, sub_zero, abs_of_pos hx_pos]
    have hinv := norm_geom_eAdd_le_inv (N - d) x (by rw [hdist]; exact hx_pos)
    rw [hdist] at hinv
    have hsimp : 1 / (2 * x) = (Q₂ : ℝ) / (4 * (h : ℝ) * (d : ℝ)) := by
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [x]
      field_simp [hQne, ne_of_gt hhpos, hdne]
      ring
    rwa [hsimp] at hinv
  have hsum_d :
      ∑ d ∈ Finset.Ico 1 N, ‖∑ n ∈ range (N - d), g (n + d) * star (g n)‖ ≤
        (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (4 * (h : ℝ)) := by
    calc ∑ d ∈ Finset.Ico 1 N, ‖∑ n ∈ range (N - d), g (n + d) * star (g n)‖
        ≤ ∑ d ∈ Finset.Ico 1 N, (Q₂ : ℝ) / (4 * (h : ℝ) * (d : ℝ)) := Finset.sum_le_sum hd_bound
      _ = ((Q₂ : ℝ) / (4 * (h : ℝ))) * ∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ ((Q₂ : ℝ) / (4 * (h : ℝ))) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hd ⊢; omega
      _ ≤ ((Q₂ : ℝ) / (4 * (h : ℝ))) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log N hN) (by positivity)
      _ = (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (4 * (h : ℝ)) := by ring
  have hmul2 : 2 * ((Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (4 * (h : ℝ))) =
      (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (2 * (h : ℝ)) := by ring
  linarith

lemma fejer_kernel_lower {H : ℕ} (hH : 1 ≤ H) (x : ℝ) (hx : distInt x ≤ 1 / (6 * (H : ℝ))) :
    (H : ℝ) / 4 ≤ (1 / (H : ℝ)) * ‖∑ j ∈ range H, eAdd ((j : ℝ) * x)‖ ^ 2 := by
  have hHpos : (0 : ℝ) < H := by positivity
  set y : ℝ := x - (round x : ℝ)
  have hy_abs : |y| ≤ 1 / (6 * (H : ℝ)) := hx
  have hsum_eq : ∑ j ∈ range H, eAdd ((j : ℝ) * x) = ∑ j ∈ range H, eAdd ((j : ℝ) * y) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : (j : ℝ) * x = (j : ℝ) * y + ((j * round x : ℤ) : ℝ) := by
      simp only [y]; push_cast; ring
    rw [harg, eAdd_add_int]
  rw [hsum_eq]
  have hre_ge : (H : ℝ) / 2 ≤ (∑ j ∈ range H, eAdd ((j : ℝ) * y)).re := by
    rw [Complex.re_sum]
    have hterm : ∀ j ∈ range H, (1 : ℝ) / 2 ≤ (eAdd ((j : ℝ) * y)).re := by
      intro j hj
      have hjlt : j < H := Finset.mem_range.mp hj
      have hre_cos : (eAdd ((j : ℝ) * y)).re = Real.cos (2 * Real.pi * ((j : ℝ) * y)) := by
        simp only [eAdd]
        have harg : (2 : ℂ) * Real.pi * Complex.I * (((j : ℝ) * y : ℝ) : ℂ) =
            ((2 * Real.pi * ((j : ℝ) * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      rw [hre_cos]
      have hang_abs : |2 * Real.pi * ((j : ℝ) * y)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have hjle : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_of_lt hjlt)
        have h1 : (j : ℝ) * |y| ≤ (H : ℝ) * (1 / (6 * (H : ℝ))) :=
          mul_le_mul hjle hy_abs (abs_nonneg y) (le_of_lt hHpos)
        have h2 : (H : ℝ) * (1 / (6 * (H : ℝ))) = 1 / 6 := by field_simp [ne_of_gt hHpos]
        nlinarith [Real.pi_pos]
      have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * ((j : ℝ) * y)) := by
        rw [← Real.cos_abs (2 * Real.pi * ((j : ℝ) * y))]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, le_trans hang_abs (by nlinarith [Real.pi_pos])⟩
          ⟨by positivity, by nlinarith [Real.pi_pos]⟩
          hang_abs
      rw [Real.cos_pi_div_three] at hcos_ge
      exact hcos_ge
    calc (H : ℝ) / 2 = ∑ _j ∈ range H, ((1 : ℝ) / 2) := by simp; ring
      _ ≤ ∑ j ∈ range H, (eAdd ((j : ℝ) * y)).re := Finset.sum_le_sum hterm
  have hnorm_ge : (H : ℝ) / 2 ≤ ‖∑ j ∈ range H, eAdd ((j : ℝ) * y)‖ :=
    le_trans hre_ge (Complex.re_le_norm _)
  have hsq : ((H : ℝ) / 2) ^ 2 ≤ ‖∑ j ∈ range H, eAdd ((j : ℝ) * y)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_ge 2
  calc (H : ℝ) / 4 = (1 / (H : ℝ)) * ((H : ℝ) / 2) ^ 2 := by field_simp [ne_of_gt hHpos]; ring
    _ ≤ (1 / (H : ℝ)) * ‖∑ j ∈ range H, eAdd ((j : ℝ) * y)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

lemma carry_bad_count_bound {Q₂ N H : ℕ} {Δ : ℝ}
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / (6 * (H : ℝ)))
    (h4HN : 4 * H * N < Q₂) (hNH : N * H ≤ Q₂) :
    (((range N).filter (fun n => (Q₂ : ℝ) * (1 - Δ) ≤ ((n ^ 2 % Q₂ : ℕ) : ℝ))).card : ℝ) ≤
      4 * (N : ℝ) / (H : ℝ) +
        16 * Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ)) / (H : ℝ)) := by
  have hQpos : 0 < Q₂ := by nlinarith
  have hQne : (Q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hHpos : (0 : ℝ) < H := by positivity
  -- Indicator bound via Fejer kernel
  have hfejer_sum :
      (((range N).filter (fun n => (Q₂ : ℝ) * (1 - Δ) ≤ ((n ^ 2 % Q₂ : ℕ) : ℝ))).card : ℝ) ≤
      (4 / ((H : ℝ) ^ 2)) *
        ∑ n ∈ range N, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ ^ 2 := by
    have hcard :
        (((range N).filter (fun n => (Q₂ : ℝ) * (1 - Δ) ≤ ((n ^ 2 % Q₂ : ℕ) : ℝ))).card : ℝ) =
        ∑ n ∈ range N, if (Q₂ : ℝ) * (1 - Δ) ≤ ((n ^ 2 % Q₂ : ℕ) : ℝ) then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with hcond
    · have hdist : distInt (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) ≤ Δ := by
        have hdm := Nat.div_add_mod (n ^ 2) Q₂
        have hrem_lt : n ^ 2 % Q₂ < Q₂ := Nat.mod_lt (n ^ 2) hQpos
        have harg : ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ) - ((n ^ 2 / Q₂ + 1 : ℕ) : ℤ) =
            (((n ^ 2 % Q₂ : ℕ) : ℝ) - (Q₂ : ℝ)) / (Q₂ : ℝ) := by
          have hdmR : ((n ^ 2 : ℕ) : ℝ) = (Q₂ : ℝ) * ((n ^ 2 / Q₂ : ℕ) : ℝ) + ((n ^ 2 % Q₂ : ℕ) : ℝ) := by
            exact_mod_cast hdm.symm
          rw [hdmR, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
          field_simp [hQne]
          ring
        have hle := distInt_le_abs_sub_int (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) ((n ^ 2 / Q₂ + 1 : ℕ) : ℤ)
        rw [harg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Q₂)] at hle
        have hsub_nonpos : ((n ^ 2 % Q₂ : ℕ) : ℝ) - (Q₂ : ℝ) ≤ 0 := by
          have : ((n ^ 2 % Q₂ : ℕ) : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast (le_of_lt hrem_lt)
          linarith
        rw [abs_of_nonpos hsub_nonpos] at hle
        have hnum : -(((n ^ 2 % Q₂ : ℕ) : ℝ) - (Q₂ : ℝ)) ≤ (Q₂ : ℝ) * Δ := by linarith
        calc distInt (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))
            ≤ -(((n ^ 2 % Q₂ : ℕ) : ℝ) - (Q₂ : ℝ)) / (Q₂ : ℝ) := hle
          _ ≤ ((Q₂ : ℝ) * Δ) / (Q₂ : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
          _ = Δ := by field_simp [hQne]
      have hlow := fejer_kernel_lower hH (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) (le_trans hdist hΔ)
      have h4 : (1 : ℝ) ≤ (4 / (H : ℝ)) * ((1 / (H : ℝ)) *
          ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 / (H : ℝ))
        have h1 : (4 / (H : ℝ)) * ((H : ℝ) / 4) = 1 := by field_simp [ne_of_gt hHpos]
        linarith
      calc (1 : ℝ) ≤ (4 / (H : ℝ)) * ((1 / (H : ℝ)) *
            ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ ^ 2) := h4
        _ = (4 / ((H : ℝ) ^ 2)) *
            ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ ^ 2 := by ring
    · positivity
  -- Expand ∑ n, ‖∑ j < H, eAdd (j * n^2 / Q₂)‖^2 into h = j₁ - j₂
  have hfejer_expand :
      ∑ n ∈ range N, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ ^ 2 ≤
        (H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ := by
    have hC :
        ((∑ n ∈ range N, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ∑ n ∈ range N, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      have hterm : ∀ n ∈ range N,
          ((‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ : ℂ) ^ 2) =
          ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
            eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) := by
        intro n _
        have h1 : ((‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ : ℂ) ^ 2) =
            (∑ j₁ ∈ range H, eAdd ((j₁ : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))) *
              star (∑ j₂ ∈ range H, eAdd ((j₂ : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        rw [h1, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [star_eAdd, ← eAdd_add]
        refine congrArg eAdd ?_
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    have hpair : ∀ j₁ ∈ range H, ∀ j₂ ∈ range H,
        (∑ n ∈ range N, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))).re ≤
          (if j₁ = j₂ then (N : ℝ) else 0) +
          (if j₂ < j₁ then ‖∑ n ∈ range N, eAdd (((j₁ - j₂ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ else 0) +
          (if j₁ < j₂ then ‖∑ n ∈ range N, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ else 0) := by
      intro j₁ _ j₂ _
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · simp only [ne_of_lt hlt, ite_false, not_lt.mpr (le_of_lt hlt), hlt, ite_true, zero_add]
        have hconj :
            ∑ n ∈ range N, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) =
            star (∑ n ∈ range N, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [star_eAdd]
          refine congrArg eAdd ?_
          rw [Nat.cast_sub (le_of_lt hlt)]
          push_cast; ring
        rw [hconj, Complex.star_def, Complex.conj_re]
        exact Complex.re_le_norm _
      · simp only [ite_true, lt_irrefl, ite_false, add_zero, sub_self, zero_mul, zero_div,
          eAdd_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          Complex.natCast_re, le_refl]
      · simp only [ne_of_gt hgt, ite_false, hgt, ite_true, not_lt.mpr (le_of_lt hgt), zero_add, add_zero]
        have heq :
            ∑ n ∈ range N, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) =
            ∑ n ∈ range N, eAdd (((j₁ - j₂ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          refine congrArg eAdd ?_
          rw [Nat.cast_sub (le_of_lt hgt)]
          push_cast; ring
        rw [heq]
        exact Complex.re_le_norm _
    have hsum_le := Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hpair j₁ hj₁ j₂ hj₂
    simp_rw [Finset.sum_add_distrib] at hsum_le
    have hdiag : ∑ j₁ ∈ range H, ∑ j₂ ∈ range H, (if j₁ = j₂ then (N : ℝ) else 0) = (H : ℝ) * (N : ℝ) := by
      have h1 : ∀ j₁ ∈ range H, ∑ j₂ ∈ range H, (if j₁ = j₂ then (N : ℝ) else 0) = (N : ℝ) :=
        fun j₁ hj₁ => by simp [hj₁]
      rw [Finset.sum_congr rfl h1]; simp
    have hlt_sum :
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (if j₁ < j₂ then ‖∑ n ∈ range N, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ else 0) ≤
        (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ := by
      have hinner : ∀ j₁ ∈ range H,
          ∑ j₂ ∈ range H,
            (if j₁ < j₂ then ‖∑ n ∈ range N, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ else 0) ≤
          ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ := by
        intro j₁ hj₁
        have hj1lt : j₁ < H := Finset.mem_range.mp hj₁
        rw [← Finset.sum_filter]
        have hbij :
            ∑ j₂ ∈ (range H).filter (fun j₂ => j₁ < j₂),
              ‖∑ n ∈ range N, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ =
            ∑ h ∈ Finset.Ico 1 (H - j₁),
              ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ := by
          refine Finset.sum_bij (fun j₂ _ => j₂ - j₁) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j₂ hj₂; simp only [Finset.mem_filter, Finset.mem_range] at hj₂
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
          · intro h hh; simp only [Finset.mem_Ico] at hh
            refine ⟨j₁ + h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun _ _ _ => norm_nonneg _)
        simp only [Finset.mem_Ico] at hh ⊢; omega
      calc _ ≤ ∑ _j₁ ∈ range H, ∑ h ∈ Finset.Ico 1 H,
            ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ := Finset.sum_le_sum hinner
        _ = _ := by simp
    have hgt_sum :
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (if j₂ < j₁ then ‖∑ n ∈ range N, eAdd (((j₁ - j₂ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ else 0) ≤
        (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ := by
      rw [Finset.sum_comm]
      exact hlt_sum
    have hsum_le' :
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (∑ n ∈ range N, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))).re ≤
        (∑ j₁ ∈ range H, ∑ j₂ ∈ range H, (if j₁ = j₂ then (N : ℝ) else 0)) +
        (∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (if j₂ < j₁ then ‖∑ n ∈ range N, eAdd (((j₁ - j₂ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ else 0)) +
        (∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (if j₁ < j₂ then ‖∑ n ∈ range N, eAdd (((j₂ - j₁ : ℕ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ else 0)) := by
      simpa only [Finset.sum_add_distrib] using hsum_le
    have hinner_re :
        (∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ∑ n ∈ range N, (eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))).re) =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          (∑ n ∈ range N, eAdd (((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))).re :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Complex.re_sum _ _).symm
    rw [hinner_re]
    linarith
  -- Apply weyl_quad_bound to each h ∈ Ico 1 H
  have hsum_weyl :
      ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ ≤
        2 * Real.sqrt (H : ℝ) * Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))) := by
    have hterm : ∀ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ ≤
          Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))) * ((1 : ℝ) / Real.sqrt (h : ℝ)) := by
      intro h hh
      simp only [Finset.mem_Ico] at hh
      have hh1 : 1 ≤ h := hh.1
      have h4hN : 4 * h * N < Q₂ := by nlinarith
      have hw := weyl_quad_bound hh1 hN h4hN
      have hN_le : (N : ℝ) ≤ (Q₂ : ℝ) / (h : ℝ) := by
        have hnat : N * h ≤ Q₂ := by nlinarith
        have hR : (N : ℝ) * (h : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hnat
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < h)]
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      have hsq_le : ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖ ^ 2 ≤
          (Q₂ : ℝ) * (2 + Real.log (N : ℝ)) / (h : ℝ) := by
        have hhalf : (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (2 * (h : ℝ)) ≤
            (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (h : ℝ) := by
          have hnum : 0 ≤ (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) := by positivity
          exact div_le_div_of_nonneg_left hnum (by positivity) (by linarith [show (0 : ℝ) < h by positivity])
        have hsum_q : (Q₂ : ℝ) / (h : ℝ) + (Q₂ : ℝ) * (1 + Real.log (N : ℝ)) / (h : ℝ) =
            (Q₂ : ℝ) * (2 + Real.log (N : ℝ)) / (h : ℝ) := by ring
        linarith
      have hrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by positivity)] at hrt
      simpa [div_eq_mul_inv, one_div] using hrt
    calc ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ range N, eAdd ((h : ℝ) * ((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ))‖
        ≤ ∑ h ∈ Finset.Ico 1 H, Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))) * ((1 : ℝ) / Real.sqrt (h : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))) * ∑ h ∈ Finset.Ico 1 H, ((1 : ℝ) / Real.sqrt (h : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))) * (2 * Real.sqrt (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le H) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (H : ℝ) * Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))) := by ring
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hcomb :
      (4 / ((H : ℝ) ^ 2)) *
        ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * (2 * Real.sqrt (H : ℝ) * Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))))) =
      4 * (N : ℝ) / (H : ℝ) + 16 * Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ)) / (H : ℝ)) := by
    have hsqrtH_ne : Real.sqrt (H : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hHpos)
    rw [Real.sqrt_div (by positivity)]
    have hsqH : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt (le_of_lt hHpos)
    field_simp [ne_of_gt hHpos, hsqrtH_ne]
    have hrew : 4 * Real.sqrt (H : ℝ) * ((N : ℝ) + 2 ^ 2 * Real.sqrt (H : ℝ) *
        Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ)))) =
      4 * (N : ℝ) * Real.sqrt (H : ℝ) + 16 * (Real.sqrt (H : ℝ) ^ 2) *
        Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))) := by ring
    rw [hrew, hsqH]
    ring
  have hstep1 :
      (4 / ((H : ℝ) ^ 2)) *
        ∑ n ∈ range N, ‖∑ j ∈ range H, eAdd ((j : ℝ) * (((n ^ 2 : ℕ) : ℝ) / (Q₂ : ℝ)))‖ ^ 2 ≤
      (4 / ((H : ℝ) ^ 2)) *
        ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * (2 * Real.sqrt (H : ℝ) * Real.sqrt ((Q₂ : ℝ) * (2 + Real.log (N : ℝ))))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2H : 0 ≤ 2 * (H : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hsum_weyl h2H]
  linarith

lemma carry_truncation_bound {q : ℕ} (hq : 2 ≤ q) (α : ℝ) {ν ρ κ N r : ℕ}
    (hN : N ≤ q ^ ν) (hr : r < q ^ ρ) (hρν : ρ ≤ ν) :
    ‖(∑ n ∈ range N, fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2))) -
      (∑ n ∈ range N, fTrunc q α (ν + ρ + κ) ((n + r) ^ 2) * star (fTrunc q α (ν + ρ + κ) (n ^ 2)))‖ ≤
      2 * (((range N).filter (fun n =>
        ((q ^ (ν + ρ + κ) : ℕ) : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) ≤
          ((n ^ 2 % q ^ (ν + ρ + κ) : ℕ) : ℝ))).card : ℝ) := by
  set lam := ν + ρ + κ
  set Q₂ := q ^ lam
  have hQ₂pos : 0 < Q₂ := pow_pos (by omega) lam
  have hqκ_pos : (0 : ℝ) < (q ^ κ : ℕ) := by positivity
  have hdiff_eq :
      (∑ n ∈ range N, fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2))) -
      (∑ n ∈ range N, fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))) =
      ∑ n ∈ range N,
        (fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2)) -
          fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))) := by
    rw [Finset.sum_sub_distrib]
  rw [hdiff_eq]
  have hgood_zero : ∀ n ∈ range N,
      ¬ (((Q₂ : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) ≤ ((n ^ 2 % Q₂ : ℕ) : ℝ))) →
      fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2)) -
        fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2)) = 0 := by
    intro n hn hgood
    have hnlt : n < q ^ ν := lt_of_lt_of_le (Finset.mem_range.mp hn) hN
    have hlt_real : ((n ^ 2 % Q₂ : ℕ) : ℝ) < (Q₂ : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) := lt_of_not_ge hgood
    have hQ₂_split : (Q₂ : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) =
        (Q₂ : ℝ) - 3 * ((q ^ (ν + ρ) : ℕ) : ℝ) := by
      have hpow : Q₂ = q ^ (ν + ρ) * q ^ κ := by simp only [Q₂, lam, pow_add]
      have hpowR : (Q₂ : ℝ) = ((q ^ (ν + ρ) : ℕ) : ℝ) * ((q ^ κ : ℕ) : ℝ) := by exact_mod_cast hpow
      rw [hpowR]
      field_simp [ne_of_gt hqκ_pos]
    rw [hQ₂_split] at hlt_real
    have hrem_lt_nat : n ^ 2 % Q₂ + 3 * q ^ (ν + ρ) < Q₂ := by
      have hR : ((n ^ 2 % Q₂ + 3 * q ^ (ν + ρ) : ℕ) : ℝ) < (Q₂ : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact_mod_cast hR
    have hinc_le : 2 * n * r + r ^ 2 < 3 * q ^ (ν + ρ) := by
      have hnr : n * r < q ^ (ν + ρ) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hnlt hr
      have hr2 : r ^ 2 < q ^ (ν + ρ) := by
        have hr_le : r < q ^ ν := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hρν)
        rw [sq, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hr_le hr
      have h2nr : 2 * n * r = 2 * (n * r) := by ring
      omega
    have hsum_lt : n ^ 2 % Q₂ + (2 * n * r + r ^ 2) < Q₂ := by omega
    have hnr_eq : (n + r) ^ 2 = (n ^ 2 / Q₂) * Q₂ + (n ^ 2 % Q₂ + (2 * n * r + r ^ 2)) := by
      have hdm := Nat.div_add_mod (n ^ 2) Q₂
      have hsq : (n + r) ^ 2 = n ^ 2 + (2 * n * r + r ^ 2) := by ring
      linarith
    have hmod_nr : (n + r) ^ 2 % Q₂ = n ^ 2 % Q₂ + (2 * n * r + r ^ 2) := by
      rw [hnr_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsum_lt]
    have hf1 : fDigit q α ((n + r) ^ 2) = fDigit q α (n ^ 2 / Q₂) * fTrunc q α lam ((n + r) ^ 2) := by
      unfold fTrunc
      change fDigit q α ((n + r) ^ 2) = fDigit q α (n ^ 2 / Q₂) * fDigit q α ((n + r) ^ 2 % Q₂)
      rw [hmod_nr]
      conv_lhs => rw [hnr_eq]
      exact fDigit_mul_pow_add hq α lam (n ^ 2 / Q₂) _ hsum_lt
    have hf2 : fDigit q α (n ^ 2) = fDigit q α (n ^ 2 / Q₂) * fTrunc q α lam (n ^ 2) := by
      unfold fTrunc
      change fDigit q α (n ^ 2) = fDigit q α (n ^ 2 / Q₂) * fDigit q α (n ^ 2 % Q₂)
      have hdm : n ^ 2 = (n ^ 2 / Q₂) * Q₂ + n ^ 2 % Q₂ := by
        have := Nat.div_add_mod (n ^ 2) Q₂; linarith
      conv_lhs => rw [hdm]
      exact fDigit_mul_pow_add hq α lam (n ^ 2 / Q₂) (n ^ 2 % Q₂) (Nat.mod_lt _ hQ₂pos)
    rw [hf1, hf2, star_mul']
    have hunit : fDigit q α (n ^ 2 / Q₂) * star (fDigit q α (n ^ 2 / Q₂)) = 1 := by
      unfold fDigit; rw [star_eAdd, ← eAdd_add, add_neg_cancel, eAdd_zero]
    have hcalc : fDigit q α (n ^ 2 / Q₂) * fTrunc q α lam ((n + r) ^ 2) *
        (star (fDigit q α (n ^ 2 / Q₂)) * star (fTrunc q α lam (n ^ 2))) =
        (fDigit q α (n ^ 2 / Q₂) * star (fDigit q α (n ^ 2 / Q₂))) *
          (fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))) := by ring
    rw [hcalc, hunit, one_mul, sub_self]
  calc ‖∑ n ∈ range N, (fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2)) -
          fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2)))‖
      ≤ ∑ n ∈ range N, ‖fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2)) -
          fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))‖ := norm_sum_le _ _
    _ = ∑ n ∈ (range N).filter (fun n => (Q₂ : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) ≤ ((n ^ 2 % Q₂ : ℕ) : ℝ)),
          ‖fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2)) -
            fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))‖ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        simp only [Finset.mem_filter, hn, true_and] at hnot
        rw [hgood_zero n hn hnot, norm_zero]
    _ ≤ ∑ _n ∈ (range N).filter (fun n => (Q₂ : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) ≤ ((n ^ 2 % Q₂ : ℕ) : ℝ)), (2 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        calc ‖fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2)) -
                fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))‖
            ≤ ‖fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2))‖ +
                ‖fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))‖ := norm_sub_le _ _
          _ = 2 := by simp only [norm_mul, norm_star, norm_fDigit, norm_fTrunc]; norm_num
    _ = 2 * (((range N).filter (fun n =>
          ((q ^ (ν + ρ + κ) : ℕ) : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) ≤
            ((n ^ 2 % q ^ (ν + ρ + κ) : ℕ) : ℝ))).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm, Q₂, lam]

end

end MauduitRivat2009
