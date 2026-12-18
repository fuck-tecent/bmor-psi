import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Module.NatInt

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis

section

variable {A : Type*} [Ring A]

def ringCommutator (u v : A) : A := u * v - v * u

@[simp] theorem ringCommutator_apply (u v : A) :
    ringCommutator u v = u * v - v * u := rfl

theorem ringCommutator_mul (u v x : A) :
    ringCommutator (u * v) x =
      u * ringCommutator v x + ringCommutator u x * v := by
  simp only [ringCommutator]
  noncomm_ring

theorem ringCommutator_pow (z x : A) (h : ringCommutator z x = 1) :
    ∀ n : ℕ, ringCommutator (z ^ n) x = n • z ^ (n - 1)
  | 0 => by simp [ringCommutator]
  | n + 1 => by
      rw [pow_succ, ringCommutator_mul, h, ringCommutator_pow z x h n]
      by_cases hn : n = 0
      · subst n
        simp
      · rw [smul_mul_assoc, Nat.succ_sub_one, mul_one, add_nsmul]
        have hpow : z ^ (n - 1) * z = z ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
        rw [hpow, one_nsmul]
        exact add_comm _ _

end

end AlgebraicAnalysis
