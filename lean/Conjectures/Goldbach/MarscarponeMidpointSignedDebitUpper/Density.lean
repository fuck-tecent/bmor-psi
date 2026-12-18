import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Levels

namespace SignedDebit
open Finset Filter MidpointRows MidpointWindow MidpointSeed MidpointWorkbench MidpointDebit
open scoped Classical
noncomputable section

def density (N q L : ℕ) (X : ℝ) (v : Finset ℕ → ℝ) :=
  ∑ s ∈ subsets N L X, v s *
    (if (s.prod id).Coprime (N*q) then 1/((s.prod id).totient:ℝ) else 0)

theorem model_mul (N q m d : ℕ) [Fact q.Prime] (hc : m.Coprime d) :
    modelCount N q (m*d) = modelCount N q m *
      (if d.Coprime (N*q) then 1/(d.totient:ℝ) else 0) := by
  unfold modelCount
  rw [Nat.totient_mul hc,Nat.cast_mul]
  simp only [Nat.coprime_mul_iff_left]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;> (first | tauto | ring)

theorem density_eq {N q D L r t : ℕ} [Fact q.Prime] {X : ℝ}
    (h : Parameters N D L r t X) (v : Finset ℕ → ℝ) :
    mainTerm N q D (liftWeight N (marked r t) L X v) =
      modelCount N q (marked r t)*density N q L X v := by
  unfold mainTerm density
  rw [lift_sum v (fun d => modelCount N q d) h.pos h.fit,mul_sum]
  apply sum_congr rfl
  intro s hs
  have hc : (marked r t).Coprime (s.prod id) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨_,hpr,hlt⟩ := mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)
    have h₁ := (Nat.coprime_primes h.first hpr).mpr
      (ne_of_gt (by exact_mod_cast hlt.trans_le h.left))
    have h₂ := (Nat.coprime_primes h.second hpr).mpr
      (ne_of_gt (by exact_mod_cast hlt.trans_le h.right))
    unfold marked
    split
    · exact h₁
    · exact Nat.coprime_mul_iff_left.mpr ⟨h₁,h₂⟩
  rw [modulus,model_mul _ _ _ _ hc,mul_left_comm]

end
end SignedDebit
