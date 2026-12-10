import Mathlib

open Finset ArithmeticFunction
noncomputable section
namespace GoldbachEight

def dilatedWeight (q : ℕ) : ℝ := if 3 ∣ q then vonMangoldt (q/3) else 0

lemma dilated_nonneg (q : ℕ) : 0 ≤ dilatedWeight q := by
  unfold dilatedWeight
  split_ifs <;> positivity

lemma dilated_le_log {q N : ℕ} (hq : q ≤ N) : dilatedWeight q ≤ Real.log N := by
  unfold dilatedWeight
  split_ifs
  · by_cases hp : 0 < q/3
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hp)
        (by exact_mod_cast (Nat.div_le_self q 3).trans hq))
    · have hz : q/3=0 := by omega
      simp [hz,Real.log_natCast_nonneg]
  · exact Real.log_natCast_nonneg _

lemma dilated_sum (X : ℕ) :
    ∑ q ∈ Icc 1 X, dilatedWeight q ≤ (Real.log 4+4)*X := by
  classical
  let A := (Icc 1 X).filter (fun q => 3 ∣ q)
  have sub : A.image (· / 3) ⊆ Icc 1 X := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hd⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Icc.mp hs
    exact mem_Icc.mpr ⟨by omega,(Nat.div_le_self q 3).trans hi⟩
  have inj : Set.InjOn (fun q : ℕ => q / 3) (A : Set ℕ) := by
    intro x hx y hy eq
    have dx := (mem_filter.mp hx).2
    have dy := (mem_filter.mp hy).2
    change x / 3 = y / 3 at eq
    omega
  calc
    _ = ∑ q ∈ A, vonMangoldt (q/3) := by simp [dilatedWeight,A,sum_filter]
    _ = ∑ q ∈ A.image (· / 3), vonMangoldt q := (sum_image inj).symm
    _ ≤ ∑ q ∈ Icc 1 X, vonMangoldt q := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := by
      simpa [Chebyshev.psi,← Icc_add_one_left_eq_Ioc] using
        Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X : 0 ≤ (X:ℝ))

end GoldbachEight
