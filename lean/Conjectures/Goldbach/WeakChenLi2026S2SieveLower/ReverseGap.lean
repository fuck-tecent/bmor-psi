import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseBuchstab

/-! Exact differences from the Euler product in the ordinary Rosser recursions. -/

noncomputable section
namespace Wang2.Reverse

open Finset Dyadic2k.RI WangSieve

variable {d : ℕ} {P : Finset ℕ}

theorem V_sub_mass (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (hd : 0 < d) :
    rosserDensityProduct P - mass false d P =
      ∑ p ∈ P, (1 / ((p:ℝ)-1)) *
        (mass true (d/p) (P.filter (· < p)) - rosserDensityProduct (P.filter (· < p))) := by
  rw [V_eq, mass_lower hP hd]
  simp_rw [mul_sub, sum_sub_distrib]
  ring

theorem mass_sub_V (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (hd : 0 < d) :
    mass true d P - rosserDensityProduct P =
      ∑ p ∈ P, (1 / ((p:ℝ)-1)) * (if p^3 ≤ d then
        rosserDensityProduct (P.filter (· < p)) - mass false (d/p) (P.filter (· < p))
        else rosserDensityProduct (P.filter (· < p))) := by
  rw [V_eq, mass_upper hP hd, sub_sub_sub_cancel_left, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← mul_sub]
  split <;> simp

private theorem both_bounds (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (hd : 0 < d) :
    ((∀ p ∈ P, p^2 ≤ d) → mass false d P ≤ rosserDensityProduct P) ∧
    rosserDensityProduct P ≤ mass true d P := by
  induction P using Finset.strongInductionOn generalizing d with
  | _ P ih =>
    have hsub (p) (hp : p ∈ P) : P.filter (· < p) ⊂ P := by
      refine ⟨filter_subset _ _, fun hc => ?_⟩
      exact (mem_filter.mp (hc hp)).2.false
    have hP' (p : ℕ) (q : ℕ) (hq : q ∈ P.filter (· < p)) := hP q (mem_filter.mp hq).1
    constructor
    · intro hl
      rw [← sub_nonneg, V_sub_mass hP hd]
      apply sum_nonneg
      intro p hp
      have hpd : p ≤ d := le_trans (Nat.le_self_pow (by decide) _) (hl p hp)
      have hdiv := Nat.div_pos hpd (hP p hp).1.pos
      exact mul_nonneg (phiWeight_bounds (hP p hp).2).1
        (sub_nonneg.mpr (ih _ (hsub p hp) (hP' p) hdiv).2)
    · rw [← sub_nonneg, mass_sub_V hP hd]
      apply sum_nonneg
      intro p hp
      apply mul_nonneg (phiWeight_bounds (hP p hp).2).1
      split
      next hc =>
        have hpd : p ≤ d := le_trans (Nat.le_self_pow (by decide) _) hc
        have hdiv := Nat.div_pos hpd (hP p hp).1.pos
        apply sub_nonneg.mpr
        apply (ih _ (hsub p hp) (hP' p) hdiv).1
        intro q hq
        apply Nat.le_div_iff_mul_le (hP p hp).1.pos |>.mpr
        rw [show p^3 = p^2*p by ring] at hc
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mem_filter.mp hq).2.le _)).trans hc
      next =>
        exact prod_nonneg fun q hq => sub_nonneg.mpr (phiWeight_bounds (hP' p q hq).2).2

theorem lower_le_V (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (hd : 0 < d)
    (hl : ∀ p ∈ P, p^2 ≤ d) : mass false d P ≤ rosserDensityProduct P :=
  (both_bounds hP hd).1 hl

theorem V_le_upper (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) (hd : 0 < d) :
    rosserDensityProduct P ≤ mass true d P :=
  (both_bounds hP hd).2

end Wang2.Reverse
