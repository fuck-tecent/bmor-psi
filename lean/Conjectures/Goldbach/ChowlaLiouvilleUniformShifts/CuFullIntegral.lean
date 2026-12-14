import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWt

/-! Conversion of the mean-square estimate to two uniform costs,
then combination over a finite set of divisors. -/
noncomputable section
open Finset MeasureTheory
namespace CU.MA

theorem on_reduced_bound {T B : ℝ} {s : Finset ℕ} {F : ℝ → ℝ}
    {G₁ G₂ : ℕ → ℝ → ℝ} (hc : Continuous F)
    (hc₁ : ∀ g ∈ s, Continuous (G₁ g)) (hc₂ : ∀ g ∈ s, Continuous (G₂ g))
    (hr : ∀ t, F t ≤ 2 * ∑ g ∈ s, (G₁ g t + G₂ g t))
    (hb : ∀ g ∈ s, on (G₁ g) T ≤ B ∧ on (G₂ g) T ≤ B) :
    on F T ≤ 4 * s.card * B := by
  have h₁ : ∀ g ∈ s, IntegrableOn (G₁ g) (Set.Icc (-T) T) :=
    fun g hg => (hc₁ g hg).integrableOn_Icc
  have h₂ : ∀ g ∈ s, IntegrableOn (G₂ g) (Set.Icc (-T) T) :=
    fun g hg => (hc₂ g hg).integrableOn_Icc
  have hs (g : ℕ) (hg : g ∈ s) :
      IntegrableOn (fun t => G₁ g t + G₂ g t) (Set.Icc (-T) T) :=
    (h₁ g hg).add (h₂ g hg)
  have hc' : Continuous (fun t => 2 * ∑ g ∈ s, (G₁ g t + G₂ g t)) :=
    continuous_const.mul (continuous_finsetSum _ fun g hg => (hc₁ g hg).add (hc₂ g hg))
  calc
    on F T ≤ ∫ t in Set.Icc (-T) T, 2 * ∑ g ∈ s, (G₁ g t + G₂ g t) :=
      integral_mono hc.integrableOn_Icc hc'.integrableOn_Icc hr
    _ = 2 * ∑ g ∈ s, (on (G₁ g) T + on (G₂ g) T) := by
      rw [integral_const_mul, integral_finsetSum _ hs]
      congr 1
      exact sum_congr rfl fun g hg => integral_add (h₁ g hg) (h₂ g hg)
    _ ≤ 2 * ∑ _g ∈ s, (B+B) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun g hg => add_le_add (hb g hg).1 (hb g hg).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem on_normalized_bound {T E M N n U : ℝ} {f g : ℝ → ℝ} (hM : 0 < M)
    (hn : 0 < n) (hN : n ≤ 2*N) (hU : 0 ≤ U)
    (he : ∀ t, f t = (E * M * n)^2 * g t)
    (hg : on g T ≤ U / (M * n)) :
    on f T ≤ 2 * (E^2 * (M * N)) * U := by
  have hf : on f T = (E * M * n)^2 * on g T := by
    rw [show f = fun t => (E * M * n)^2 * g t from funext he]
    exact integral_const_mul _ _
  calc
    _ = _ := hf
    _ ≤ (E * M * n)^2 * (U / (M*n)) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = E^2 * M * U * n := by field_simp
    _ ≤ E^2 * M * U * (2*N) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by ring

theorem on_divisor_cost {L A U T K : ℝ} {q : ℕ}
    (hL : 8 ≤ L) (hq : 1 ≤ q) (hql : (q:ℝ) ≤ L^A) (hK : 0 ≤ K) (hT : 0 ≤ T) :
    4 * (q.divisors.card : ℝ) * (2 * K * (L^U * T)) ≤ K * L^(U + A + 10) * T := by
  have hl : 1 ≤ L := by linarith
  have hz : 0 < L := by linarith
  have hdiv : q.divisors ⊆ Icc 1 q := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)⟩
  have hc : (q.divisors.card : ℝ) ≤ L^A := by
    have ht := card_le_card hdiv
    rw [Nat.card_Icc] at ht
    exact (Nat.cast_le.mpr (show q.divisors.card ≤ q by omega)).trans hql
  have h8 : 8 ≤ L^(10:ℝ) :=
    hL.trans ((Real.rpow_one L).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)))
  rw [Real.rpow_add hz, Real.rpow_add hz]
  calc
    _ = K * (L^U * (q.divisors.card : ℝ) * 8) * T := by ring
    _ ≤ _ := by gcongr

end CU.MA
end
