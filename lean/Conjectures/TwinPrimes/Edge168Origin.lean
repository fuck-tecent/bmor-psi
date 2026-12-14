import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

theorem Conjectures.TwinPrimes.Edge168Origin : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (ψ : ZMod p → ℂ),
    ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
    let U := (Finset.univ : Finset (ZMod p)).erase 0
    let K := fun z : ZMod p => (∑ a ∈ U, ∑ b ∈ U, ψ (a+b+z/(a*b))) / (p : ℂ)
    let C := fun A B : ZMod p => ∑ h ∈ U, K (A*h) * star (K (B*h))
    C 0 0 = ((p : ℂ)-1) / (p : ℂ)^2) := by
  classical
  intro p inst ψ h0 hadd hne U K
  obtain ⟨s, hs⟩ := hne
  have hall : (∑ x : ZMod p, ψ x) = 0 := by
    have h : ψ s * (∑ x : ZMod p, ψ x) = ∑ x : ZMod p, ψ x := by
      rw [Finset.mul_sum]
      simp_rw [← hadd]
      exact Equiv.sum_comp (Equiv.addLeft s) ψ
    exact (mul_eq_zero.mp (show (ψ s - 1) * (∑ x : ZMod p, ψ x) = 0 by
      rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hs)
  have hu : (∑ x ∈ U, ψ x) = -1 := by
    have h := Finset.sum_erase_add Finset.univ ψ (Finset.mem_univ (0 : ZMod p))
    rw [hall, h0] at h
    exact eq_neg_of_add_eq_zero_left h
  have hk : K 0 = 1 / (p : ℂ) := by
    dsimp only [K]
    simp only [zero_div, add_zero, hadd, ← Finset.mul_sum, ← Finset.sum_mul, hu, neg_mul_neg, one_mul]
  intro C
  have hcard : (U.card : ℂ) = (p : ℂ) - 1 := by
    have hp : 1 ≤ p := inst.out.one_le
    simp only [U, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, Nat.cast_sub hp, Nat.cast_one]
  simp only [C, zero_mul, hk, star_div₀, star_one, star_natCast, Finset.sum_const,
    nsmul_eq_mul, hcard]
  ring
