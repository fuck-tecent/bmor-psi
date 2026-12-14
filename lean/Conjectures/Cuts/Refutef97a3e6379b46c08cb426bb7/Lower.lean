import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.PrimeBlock
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.UnitPairs
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.PairTotal

/-!
A uniform lower bound on the total prime-pair count in the sparse family
of targets. Only the cutoff for the fixed-modulus prime number theorem
depends on the chosen product of primes.
-/

open Filter Finset
namespace PreGcd

theorem lower_goal : ∃ c : ℝ, 0 < c ∧ ∀ W : ℕ, Suitable W →
    ∀ᶠ X : ℕ in atTop, c * (X : ℝ)^2 / W / Real.log X ^ 2 ≤
      ∑ t ∈ times W X, ((S (target W t)).card : ℝ) := by
  refine ⟨1 / 128, by norm_num, ?_⟩
  intro W hW
  have hW0 : 0 < W := hW.1
  have : NeZero W := ⟨hW0.ne'⟩
  have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW0
  filter_upwards [eventually_ge_atTop 24, primeBlock_bound W] with X hX hblock
  let A : ℝ := X / (8 * (W.totient : ℝ) * Real.log X)
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ = (W.totient : ℝ)^2 / W / 2 * (A * A) := by
      unfold A
      field_simp
      ring
    _ ≤ ((unitPairs W).card : ℝ) * (A * A) :=
      mul_le_mul_of_nonneg_right (unitPairs_lower hW) (mul_nonneg hA hA)
    _ = ∑ _ ∈ unitPairs W, A * A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ unitPairs W, ((primeBlock X W r).card : ℝ) *
        ((primeBlock X W (1 - r)).card : ℝ) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨h₁,h₂⟩ := mem_unitPairs.mp hr
      exact mul_le_mul (hblock r h₁) (hblock (1 - r) h₂) hA (Nat.cast_nonneg _)
    _ ≤ _ := by
      apply pair_total_le hX (unitPairs W) (primeBlock X W)
      intro r p h
      obtain ⟨hp,hpr⟩ := mem_filter.mp h
      exact ⟨hpr.1,(mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2,hpr.2⟩

end PreGcd
