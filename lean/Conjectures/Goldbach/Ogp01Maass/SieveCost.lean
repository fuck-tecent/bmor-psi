import Conjectures.Goldbach.Ogp01Maass.SieveInput

open Finset Filter
noncomputable section
namespace MaassReduction.Sift

lemma moduli {X : ℝ} (hx : 1 < X) (hy : 1000000 ≤ Real.log (Real.log X)) :
    ceilingZ X^(2*sieveOrder X) ≤ X^(1/10000:ℝ) ∧
    (2*sieveOrder X:ℕ) ≤ (34:ℝ)*Real.log (Real.log X) := by
  let y := Real.log (Real.log X)
  let b := Real.log X
  let m := 2 * sieveOrder X
  have hX : 0 < X := by linarith
  have hb : 0 < b := Real.log_pos hx
  change 1000000 ≤ y at hy
  have hy0 : 0 < y := by linarith
  have hm : (m:ℝ) ≤ 34*y := by
    unfold m sieveOrder
    push_cast
    have hr := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*y)
    change 2 * (⌈16*y⌉₊:ℝ) ≤ 34*y
    linarith
  refine ⟨?_,hm⟩
  rw [ceilingZ, ← Real.exp_nat_mul, Real.rpow_def_of_pos hX, Real.exp_le_exp]
  change (m:ℝ)*(b/y^2) ≤ b * (1/10000)
  rw [← mul_div_assoc, mul_comm (m:ℝ),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hy hy0.le,hm]

lemma count_cost {X : ℝ} {P : Finset ℕ} (hx : 1 < X)
    (hy : 1000000 ≤ Real.log (Real.log X))
    (hs : Real.log (Real.log X) ^ 2 ≤ Real.log X) (hp : P ⊆ pool X) :
    (∑ k ∈ Icc 0 (2*sieveOrder X), (Nat.choose P.card k : ℝ) * X^(99/100:ℝ)) ≤
      X * Real.exp (-Real.log (Real.log X)) := by
  let y := Real.log (Real.log X)
  let b := Real.log X
  let m := 2 * sieveOrder X
  have hX : 0 < X := by linarith
  have hb : 0 < b := Real.log_pos hx
  change 1000000 ≤ y at hy
  change y^2 ≤ b at hs
  have hy0 : 0 < y := by linarith
  obtain ⟨hzpow,hm⟩ := moduli hx hy
  change (m:ℝ) ≤ 34*y at hm
  have hc : (P.card:ℝ) ≤ ceilingZ X := by
    refine le_trans (Nat.cast_le.mpr (card_le_card (hp.trans (filter_subset _ _)))) ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.exp_pos _).le
  have hz : 1 ≤ ceilingZ X := Real.one_le_exp (div_nonneg hb.le (sq_nonneg _))
  have hsum : (∑ k ∈ Icc 0 m, (Nat.choose P.card k : ℝ) * X^(99/100:ℝ)) ≤
      Real.exp m * ((ceilingZ X)^m * X^(99/100:ℝ)) := by
    refine (sum_le_card_nsmul _ _ ((ceilingZ X)^m * X^(99/100:ℝ)) ?_).trans ?_
    · intro k hk
      have hn : 0 ≤ X^(99/100:ℝ) := by positivity
      refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.choose_le_pow P.card k)).trans ?_) hn
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) hc k).trans (pow_le_pow_right₀ hz (mem_Icc.mp hk).2)
    · rw [nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
  refine hsum.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzpow
    (by positivity : 0 ≤ X^(99/100:ℝ))) (Real.exp_pos _).le).trans ?_)
  have hxy : 1000000*y ≤ b := by nlinarith only [hy0,hy,hs]
  rw [Real.rpow_def_of_pos hX,Real.rpow_def_of_pos hX,← Real.exp_add,← Real.exp_add]
  change Real.exp ((m:ℝ) + (b*(1/10000) + b*(99/100))) ≤ X * Real.exp (-y)
  conv_rhs => lhs; rw [← Real.exp_log hX]
  rw [← Real.exp_add,Real.exp_le_exp]
  change _ ≤ b + -y
  linarith only [hxy,hm,hb]

end MaassReduction.Sift
end
