import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrFin

namespace Tr

open Finset Filter

theorem cutsmall {W b : ℕ} (hW : 1 ≤ W) (hb : 1 ≤ b) (hu : b < W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ (s : Finset ℕ), s ⊆ Finset.range M →
      |∑ i ∈ s, ((if (W*i+b).Prime ∧ Real.sqrt (M:ℝ) < ((W*i+b:ℕ):ℝ)
        then (W.totient:ℝ)/W * ArithmeticFunction.vonMangoldt (W*i+b) else 0) -
        (if (W*i+b).Prime then (W.totient:ℝ)/W * Real.log ((W*i+b:ℕ):ℝ) else 0))| ≤
      ε*(M:ℝ) := by
  have ht : Tendsto (fun M : ℕ => ε * Real.sqrt M) atTop atTop :=
    Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop (Real.log 4 + 4))] with M hM
  intro s _hs
  let k (i : ℕ) := W*i+b
  have hk : Function.Injective k := by
    intro i j hij
    dsimp [k] at hij
    exact Nat.eq_of_mul_eq_mul_left hW (by omega)
  let t := s.filter fun i => (k i : ℝ) ≤ Real.sqrt (M:ℝ)
  have hsub : t.image k ⊆ Ioc 0 ⌊Real.sqrt (M:ℝ)⌋₊ := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr ⟨by dsimp [k]; omega, Nat.le_floor (mem_filter.mp hi).2⟩
  have hsmall : (∑ i ∈ s, if (k i : ℝ) ≤ Real.sqrt (M:ℝ) then
        ArithmeticFunction.vonMangoldt (k i) else 0) ≤ Chebyshev.psi (Real.sqrt M) := by
    rw [← sum_filter]
    calc
      _ = ∑ n ∈ t.image k, ArithmeticFunction.vonMangoldt n := by
        rw [sum_image hk.injOn]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := Chebyshev.psi (Real.sqrt M)) ?_ ?_
  · refine le_trans (sum_le_sum ?_) hsmall
    intro i _
    have hn : 0 ≤ ArithmeticFunction.vonMangoldt (k i) := ArithmeticFunction.vonMangoldt_nonneg
    have hw : 0 ≤ (W.totient:ℝ)/W * ArithmeticFunction.vonMangoldt (k i) :=
      mul_nonneg (by positivity) hn
    have hw' : (W.totient:ℝ)/W * ArithmeticFunction.vonMangoldt (k i) ≤
        ArithmeticFunction.vonMangoldt (k i) := by
      apply mul_le_of_le_one_left hn
      exact (div_le_one (by exact_mod_cast (show 0 < W from lt_trans hb hu) : (0:ℝ) < W)).mpr
        (by exact_mod_cast Nat.totient_le W)
    by_cases hp : (W*i+b).Prime
    · rw [ite_eq_left hp, ← ArithmeticFunction.vonMangoldt_apply_prime hp]
      by_cases hl : (k i : ℝ) ≤ Real.sqrt (M:ℝ)
      · rw [ite_eq_left hl, ite_eq_right (fun h => not_lt.mpr hl h.2), zero_sub,
          abs_neg, abs_of_nonneg hw]
        exact hw'
      · rw [ite_eq_right hl, ite_eq_left (And.intro hp (lt_of_not_ge hl)), sub_self, abs_zero]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1), sub_self, abs_zero]
      split
      · exact hn
      · exact le_rfl
  · calc
      _ ≤ (Real.log 4 + 4) * Real.sqrt M :=
        Chebyshev.psi_le_const_mul_self (Real.sqrt_nonneg _)
      _ ≤ (ε * Real.sqrt M) * Real.sqrt M :=
        mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)
      _ = ε * M := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

end Tr
