import Mathlib

open Finset
open scoped ComplexConjugate

namespace KcShiftTuple

/-- The Hilbert-space step in Lemma 15.4. Diagonal and off-diagonal estimates
for the same prime cofactor control every bounded complex multiplier weight. -/
theorem tuple_pair_moment {ι κ : Type*} [DecidableEq ι] (S : Finset ι) (Q : Finset κ)
    (ρ : κ → ℝ) (Δ : ι → κ → ℝ) (u : ι → ℂ) (hu : ∀ a ∈ S, ‖u a‖ ≤ 1)
    {D F : ℝ} (hF : 0 ≤ F)
    (hd : ∀ a ∈ S, |∑ q ∈ Q, ρ q * Δ a q * Δ a q| ≤ D)
    (hf : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → |∑ q ∈ Q, ρ q * Δ a q * Δ b q| ≤ F) :
    ∑ q ∈ Q, ρ q * ‖∑ a ∈ S, u a * (Δ a q : ℂ)‖ ^ 2 ≤
      (S.card : ℝ) * D + (S.card : ℝ) ^ 2 * F := by
  classical
  let G := fun a b => ∑ q ∈ Q, ρ q * Δ a q * Δ b q
  have heq : ((∑ q ∈ Q, ρ q * ‖∑ a ∈ S, u a * (Δ a q : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, (u a * conj (u b)) * (G a b : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum,
      mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp only [G, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
    apply sum_congr rfl
    intros
    ring
  have hterm (a b : ι) (ha : a ∈ S) (hb : b ∈ S) :
      ‖(u a * conj (u b)) * (G a b : ℂ)‖ ≤ if b = a then D else F := by
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have huv : ‖u a‖ * ‖u b‖ ≤ 1 := by
      simpa using mul_le_mul (hu a ha) (hu b hb) (norm_nonneg _) zero_le_one
    have h := mul_le_mul_of_nonneg_right huv (abs_nonneg (G a b))
    rw [one_mul] at h
    split_ifs with hba
    · subst b; exact h.trans (hd a ha)
    · exact h.trans (hf a ha b hb (Ne.symm hba))
  have hsum (a : ι) (ha : a ∈ S) :
      (∑ b ∈ S, if b = a then D else F) ≤ D + S.card * F := by
    calc _ ≤ ∑ b ∈ S, ((if b = a then D else 0) + F) := by
               apply sum_le_sum; intro b _; split_ifs <;> linarith
         _ = _ := by simp [sum_add_distrib, ha, nsmul_eq_mul]
  calc _ ≤ ‖((∑ q ∈ Q, ρ q * ‖∑ a ∈ S, u a * (Δ a q : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]; apply le_abs_self
       _ ≤ ∑ a ∈ S, ∑ b ∈ S, ‖(u a * conj (u b)) * (G a b : ℂ)‖ := by
              rw [heq]
              exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
       _ ≤ ∑ _a ∈ S, (D + S.card * F) := sum_le_sum (fun a ha =>
              (sum_le_sum (fun b hb => hterm a b ha hb)).trans (hsum a ha))
       _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end KcShiftTuple
