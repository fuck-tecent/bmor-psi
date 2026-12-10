import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Reduce
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Stmts
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Rough

/-!
# The Type I moduli as one generic family

The moduli of `T₁` (`h = d`, `κ = ν(d)`, `ω(v) = log v - log d`) and of `T₂`
(`h = d ℓ`, `κ = -μ(d) Λ(ℓ) R_z(d ℓ)`, `ω = 1`) form one family indexed by
`Icc 1 U ⊕ (Icc 1 U × Icc 1 U)`.  Then `Φ(v) = Σ_i κ_i 1_(h_i ∣ v) ω_i(v) R_z(v / h_i)` and
`Σ_i κ_i ω_i(v) / φ(h_i) = B(v)`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- The index set. -/
noncomputable def I12 (U : ℝ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (Icc 1 (Nat.floor U)).disjSum (Icc 1 (Nat.floor U) ×ˢ Icc 1 (Nat.floor U))

def hS : ℕ ⊕ (ℕ × ℕ) → ℕ := Sum.elim (fun d => d) (fun p => p.1 * p.2)

noncomputable def κS (z : ℝ) : ℕ ⊕ (ℕ × ℕ) → ℝ :=
  Sum.elim (fun d => nuz z d) (fun p => -((ArithmeticFunction.moebius p.1 : ℝ) *
    ArithmeticFunction.vonMangoldt p.2 * Rz z (p.1 * p.2)))

noncomputable def ωS : ℕ ⊕ (ℕ × ℕ) → ℕ → ℝ :=
  Sum.elim (fun d n => Real.log (n : ℝ) - Real.log (d : ℝ)) (fun _ _ => 1)

theorem Phi_eq (z U : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Phi z U U n = ∑ i ∈ I12 U, κS z i *
      (if hS i ∣ n then ωS i n * Rz z (n / hS i) else 0) := by
  unfold Phi I12
  rw [Finset.sum_disjSum, Finset.sum_product, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    by_cases hdn : d ∣ n
    · have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
        rw [Nat.cast_div hdn (by exact_mod_cast hd0), Real.log_div (by exact_mod_cast hn)
          (by exact_mod_cast hd0)]
      simp only [hS, κS, ωS, Sum.elim_inl, hdn, ite_true]
      rw [hlog]
      ring
    · simp [hS, κS, ωS, hdn]
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases hdn : d * ℓ ∣ n
    · simp [hS, κS, ωS, hdn]
      try ring
    · simp [hS, κS, ωS, hdn]

theorem Bp_eq (z U : ℝ) (n : ℕ) :
    ∑ i ∈ I12 U, κS z i * ωS i n / ((hS i).totient : ℝ) = Bp z U n := by
  unfold Bp I12
  rw [Finset.sum_disjSum, Finset.sum_product, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    simp only [hS, κS, ωS, Sum.elim_inl]
    ring
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    simp only [hS, κS, ωS, Sum.elim_inr]
    ring

theorem hS_ne_zero (U : ℝ) : ∀ i ∈ I12 U, hS i ≠ 0 := by
  intro i hi
  unfold I12 at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inl]
    omega
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inr]
    exact Nat.mul_ne_zero (by omega) (by omega)

theorem κS_rough (z U : ℝ) : ∀ i ∈ I12 U, κS z i ≠ 0 → Rz z (hS i) = 1 := by
  intro i _ hκ
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, hS, Sum.elim_inl, nuz] at hκ ⊢
    rcases Rz_eq_zero_or_one z d with h0 | h1
    · rw [h0, mul_zero] at hκ; exact absurd rfl hκ
    · exact h1
  · simp only [κS, hS, Sum.elim_inr] at hκ ⊢
    rcases Rz_eq_zero_or_one z (d * ℓ) with h0 | h1
    · rw [h0, mul_zero, neg_zero] at hκ; exact absurd rfl hκ
    · exact h1

end KcShiftP71.TypeI
