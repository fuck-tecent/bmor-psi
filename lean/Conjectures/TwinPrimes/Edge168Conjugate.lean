import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

theorem Conjectures.TwinPrimes.Edge168Conjugate : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (ψ : ZMod p → ℂ),
    ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
    let U := (Finset.univ : Finset (ZMod p)).erase 0
    let K := fun z : ZMod p => (∑ a ∈ U, ∑ b ∈ U, ψ (a+b+z/(a*b))) / (p : ℂ)
    let R := fun A B : ZMod p => ∑ h ∈ U, K (A*h) * star (K (B*h)) * ψ h
    ∀ A B, star (R A B) = R (-B) (-A)) := by
  classical
  intro p inst ψ h0 hadd _ U K R A B
  have hc (x : ZMod p) : star (ψ x) = ψ (-x) := by
    have hp (n : ℕ) : ψ (n • x) = ψ x ^ n := by
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
    have hp' : ψ x ^ p = 1 := by
      rw [← hp, nsmul_eq_mul, ZMod.natCast_self, zero_mul, h0]
    have hn := Complex.norm_eq_one_of_pow_eq_one hp' inst.out.ne_zero
    exact (Complex.inv_eq_conj hn).symm.trans (inv_eq_of_mul_eq_one_right (by
      rw [← hadd, add_neg_cancel, h0]))
  have hu : ∀ h ∈ U, -h ∈ U := by
    intro h hmem
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hmem).1, Finset.mem_univ _⟩
  dsimp only [R]
  rw [star_sum]
  refine Finset.sum_bij' (fun h _ => -h) (fun h _ => -h) hu hu
    (fun h _ => neg_neg h) (fun h _ => neg_neg h) ?_
  intro h _
  simp only [star_mul, star_star, hc h, neg_mul_neg]
  ring
