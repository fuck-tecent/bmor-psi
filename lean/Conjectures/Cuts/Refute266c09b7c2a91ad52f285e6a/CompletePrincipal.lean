import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace SignedArcs

theorem weighted_completion_error
    (S : Finset ℕ) (test : ℕ → Prop) [DecidablePred test]
    (A W : ℕ → ℂ) (J : ℂ) {L H d M : ℝ}
    (hd : 0≤d) (hM : 0≤M)
    (hL : ∑ q ∈ S.filter test, ‖A q‖ ≤ L)
    (hH : ∑ q ∈ S.filter (fun q => ¬test q), ‖A q‖ ≤ H)
    (hsmall : ∀ q∈S, test q → ‖W q-J‖≤d)
    (hbig : ∀ q∈S, ¬test q → ‖W q-J‖≤M) :
    ‖(∑ q∈S,A q*W q)-(∑ q∈S,A q)*J‖≤L*d+H*M := by
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le ..).trans
  let B : ℕ → ℝ := fun q => ‖A q*(W q-J)‖
  have he := sum_filter_add_sum_filter_not S test B
  change ∑ q∈S, B q≤_
  rw [← he]
  apply add_le_add
  · calc
      _ ≤ ∑ q∈S.filter test, ‖A q‖*d := by
        apply sum_le_sum
        intro q hq
        have ht := mem_filter.mp hq
        dsimp only [B]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hsmall q ht.1 ht.2) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hL hd
  · calc
      _ ≤ ∑ q∈S.filter (fun q => ¬test q), ‖A q‖*M := by
        apply sum_le_sum
        intro q hq
        have ht := mem_filter.mp hq
        dsimp only [B]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbig q ht.1 ht.2) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hH hM

theorem weighted_difference_completion_error
    (S T : Finset ℕ) (hTS : T ⊆ S)
    (A W V : ℕ → ℂ) (J : ℂ) {eS eT : ℝ}
    (hS : ‖(∑ q∈S,A q*W q)-(∑ q∈S,A q)*J‖≤eS)
    (hT : ‖(∑ q∈T,A q*V q)-(∑ q∈T,A q)*J‖≤eT) :
    ‖((∑ q∈S,A q*W q)-(∑ q∈T,A q*V q))-(∑ q∈S \ T,A q)*J‖ ≤ eS+eT := by
  have hsum := Finset.sum_sdiff (f:=A) hTS
  rw [eq_sub_of_add_eq hsum]
  have hg : ((∑ q∈S,A q*W q)-(∑ q∈T,A q*V q))-
      ((∑ q∈S,A q)-(∑ q∈T,A q))*J =
      ((∑ q∈S,A q*W q)-(∑ q∈S,A q)*J) -
      ((∑ q∈T,A q*V q)-(∑ q∈T,A q)*J) := by ring
  rw [hg]
  exact (norm_sub_le _ _).trans (add_le_add hS hT)

end SignedArcs
