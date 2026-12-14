import Mathlib

namespace AP

open Height

theorem schmidt_height {ι K : Type} [Fintype ι] [Nonempty ι] [Field K] [NumberField K]
    (a z : ι → K) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, mulHeight (fun i => a i * z i ^ n) ≤ C ^ (n+1) := by
  let C := mulHeight a + mulHeight z
  have haC : mulHeight a < C := lt_add_of_pos_right _ (mulHeight_pos z)
  have hzC : mulHeight z ≤ C := le_add_of_nonneg_left (mulHeight_pos a).le
  refine ⟨C, (one_le_mulHeight a).trans_lt haC, fun n => ?_⟩
  change mulHeight (a * z ^ n) ≤ C ^ (n+1)
  refine (mulHeight_mul_le a (z ^ n)).trans ?_
  rw [mulHeight_pow, pow_succ' C]
  exact mul_le_mul haC.le (pow_le_pow_left₀ (mulHeight_pos z).le hzC n)
    (pow_nonneg (mulHeight_pos z).le n) ((mulHeight_pos a).le.trans haC.le)

end AP
