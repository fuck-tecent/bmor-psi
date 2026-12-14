import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Row
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Atom
namespace Phase
def term (m : ℕ) (c : ℤ) : Row := ⟨atom m c,1,decide (|c| ≤ 2^50)⟩
lemma term_ok {m : ℕ} (c : ℤ) (hm : ∀ t<2048, lane m t = 0 ∨ lane m t = 1) :
    Sound (term m c) (fun t => c*(lane m t:ℤ)) := by
  intro p _ t ht
  have h : |c| ≤ 2^50 := of_decide_eq_true (show decide (|c| ≤ 2^50) = true from p)
  have le := (abs_le.mp h).2
  have eq := atom_ok h hm ht
  simp only [term, Nat.cast_one, one_mul]
  constructor
  · exact eq
  · rcases hm t ht with e|e <;> rw [e] at eq <;> norm_num only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] at eq <;> omega
end Phase
