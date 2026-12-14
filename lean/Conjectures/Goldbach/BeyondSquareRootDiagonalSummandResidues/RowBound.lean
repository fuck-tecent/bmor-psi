import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowAverage
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowWeights
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowResidue

namespace GBDiag

noncomputable section
open Finset GreenTao
open scoped BigOperators

namespace Row

theorem const_mean {W m : ℕ} (hR : 2 ≤ R m) (hW : 0 < W) (hWR : W ≤ R m)
    (hp : (primeMods m).Nonempty) (b c N : ℕ) (S : Finset ℤ) :
    (𝔼 r ∈ primeMods m, ∑ t ∈ S, rowDelta W r b c N (indH N) (indH N) t ^ 2) ≤
      4 * (S.card : ℝ) * (R m : ℝ)^2 := by
  refine expect_le hp fun r hr => ?_
  have : Fact r.Prime := ⟨(mem_filter.mp hr).2⟩
  obtain ⟨hr₁,hr₂⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  calc
    _ ≤ ∑ _t ∈ S, (2 * (R m : ℝ))^2 := by
      refine sum_le_sum fun t _ => ?_
      have he : |rowDelta W r b c N (indH N) (indH N) t| ≤ (r : ℝ) := by
        rw [delta_ind (hR.trans_lt hr₁) hW (hWR.trans_lt hr₁)]
        exact row_residue (r := r) (by omega) _ _ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he.trans (by exact_mod_cast hr₂)) 2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem mean_four {u v : ℤ → ℝ} (W m b c N : ℕ) (S : Finset ℤ) :
    (𝔼 r ∈ primeMods m, ∑ t ∈ S, rowDelta W r b c N (u + indH N) (v + indH N) t ^ 2) ≤
    4 * ((𝔼 r ∈ primeMods m, ∑ t ∈ S, rowDelta W r b c N u v t ^ 2) +
      (𝔼 r ∈ primeMods m, ∑ t ∈ S, rowDelta W r b c N u (indH N) t ^ 2) +
      (𝔼 r ∈ primeMods m, ∑ t ∈ S, rowDelta W r b c N (indH N) v t ^ 2) +
      (𝔼 r ∈ primeMods m, ∑ t ∈ S, rowDelta W r b c N (indH N) (indH N) t ^ 2)) := by
  simp only [← expect_add_distrib, mul_expect, ← sum_add_distrib, mul_sum]
  exact expect_le_expect fun r _ => sum_le_sum fun t _ => delta_add_sq W r b c N u v t

private theorem coeff_pay (η N S R : ℝ) (hη : 0 < η) (hN : 0 ≤ N) (hS : 0 ≤ S) :
    4 * (256 * N^3 * (Real.sqrt η * Real.sqrt η) +
         256 * N^3 * (Real.sqrt η * 3) + 256 * N^3 * (3 * Real.sqrt η) +
         4 * S * R^2) ≤
        10^6 * N^3 * (η + Real.sqrt η) + 10^6 * S * R^2 := by
  rw [Real.mul_self_sqrt hη.le]
  linarith only [show 0 ≤ N^3 * η by positivity,
    show 0 ≤ N^3 * Real.sqrt η by positivity, show 0 ≤ S * R^2 by positivity]

end Row

open Row in
theorem row_bound {w m b c : ℕ} {η : ℝ} (hη : 0 < η)
    (hR : 2 ≤ R m) (hW : 0 < gtW w) (hWR : gtW w ≤ R m)
    (hH : R m ≤ H w m)
    (hb : b ∈ unitsOf (gtW w)) (hc : c ∈ unitsOf (gtW w))
    (he : ∀ d ∈ unitsOf (gtW w),
      (𝔼 r ∈ primeMods m, energy (H w m) (Y w m) r (bal w d m)) ≤
        η * (H w m : ℝ) * (Y w m : ℝ) ^ 2)
    (S : Finset ℤ) :
    (𝔼 r ∈ primeMods m, ∑ t ∈ S,
      rowDelta (gtW w) r b c (H w m)
        (bal w b m + indH (H w m)) (bal w c m + indH (H w m)) t ^ 2) ≤
      10 ^ 6 * (H w m : ℝ) ^ 3 * (η + Real.sqrt η) +
        10 ^ 6 * (S.card : ℝ) * (R m : ℝ) ^ 2 := by
  by_cases hp : (primeMods m).Nonempty
  · have hpar := param_le hR hH
    have hconst :
        (𝔼 r ∈ primeMods m, energy (H w m) (Y w m) r (indH (H w m))) ≤
          (3 : ℝ)^2 * (H w m : ℝ) * (Y w m : ℝ)^2 :=
      expect_le hp fun r _ => ind_energy_le (M := Y w m) (H w m) r (by change 0 < 2 * (_ + 1); positivity)
    have he' (d : ℕ) (hd : d ∈ unitsOf (gtW w)) :
        (𝔼 r ∈ primeMods m, energy (H w m) (Y w m) r (bal w d m)) ≤
          (Real.sqrt η)^2 * (H w m : ℝ) * (Y w m : ℝ)^2 := by
      rw [Real.sq_sqrt hη.le]
      exact he d hd
    have h₁ := mean_sq hR hW hWR hpar (bal_support w b m) (bal_support w c m)
      (Real.sqrt_nonneg η) (Real.sqrt_nonneg η) (he' b hb) (he' c hc) b c S
    have h₂ := mean_sq hR hW hWR hpar (bal_support w b m) (ind_support _)
      (Real.sqrt_nonneg η) (by norm_num : (0:ℝ) ≤ 3) (he' b hb) hconst b c S
    have h₃ := mean_sq hR hW hWR hpar (ind_support _) (bal_support w c m)
      (by norm_num : (0:ℝ) ≤ 3) (Real.sqrt_nonneg η) hconst (he' c hc) b c S
    have h₄ := const_mean hR hW hWR hp b c (H w m) S
    refine (mean_four (gtW w) m b c (H w m) S).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
      (by norm_num : (0:ℝ) ≤ 4)) ?_
    exact coeff_pay _ _ _ _ hη (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [not_nonempty_iff_eq_empty.mp hp, expect_empty]
    positivity

end

end GBDiag
