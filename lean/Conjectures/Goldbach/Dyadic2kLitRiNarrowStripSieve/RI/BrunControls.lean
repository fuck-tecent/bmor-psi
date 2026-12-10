import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunWeights

namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open ErdosStraus.BrunHooley

private theorem exp_neg_bound_of_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ 1 / 2) {C : ℝ} (hC : (∑ p ∈ s, w p) ≤ C) :
    Real.exp (-2 * C) ≤ ∏ p ∈ s, (1 - w p) := by
  have hpoint (p : ι) (hp : p ∈ s) : Real.exp (-2 * w p) ≤ 1 - w p := by
    obtain ⟨h₀, h₁⟩ := hw p hp
    have hpos : 0 < 1 - w p := by linarith
    have hs := Real.one_sub_inv_le_log_of_pos hpos
    apply (Real.le_log_iff_exp_le hpos).mp
    apply le_trans _ hs
    have hAlg : 1 / (1 - w p) ≤ 1 + 2 * w p := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [mul_nonneg h₀ (show 0 ≤ 1 - 2 * w p by linarith)]
    rw [inv_eq_one_div]
    linarith
  calc
    _ ≤ Real.exp (∑ p ∈ s, -2 * w p) := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hC (by norm_num))
    _ = ∏ p ∈ s, Real.exp (-2 * w p) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hpoint

private theorem factorial_tail_uniform {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M : ℕ, (∑ j ∈ range M,
      C ^ (2 * (L + j) + 1) / ((2 * (L + j) + 1).factorial : ℝ)) ≤ ε := by
  let f := fun j : ℕ => C ^ j / (j.factorial : ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial C
  have hnon (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (hf.hasSum.tendsto_sum_nat.eventually_const_lt (show (∑' n, f n) - ε < ∑' n, f n by linarith))
  refine ⟨L, fun M => ?_⟩
  let g := fun j : ℕ => 2 * (L + j) + 1
  let T := (range M).image g
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have hdis : Disjoint (range L) T := by
    rw [disjoint_left]
    intro j hj hi
    obtain ⟨i, _, hij⟩ := mem_image.mp hi
    have hjL := mem_range.mp hj
    dsimp [g] at hij
    omega
  have hsum := hf.sum_le_tsum (range L ∪ T) (fun n _ => hnon n)
  rw [sum_union hdis] at hsum
  change (∑ j ∈ range M, f (g j)) ≤ ε
  rw [← sum_image (fun a _ b _ hab => hg hab)]
  exact (by linarith only [hsum, hL L le_rfl] : (∑ n ∈ T, f n) ≤ ε)

/-- A common bound on each block's local density gives an arbitrarily small
    total omitted factorial tail with truncation ranks increasing by one. -/
theorem brun_tail_arbitrarily_small (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M : ℕ, ∀ (P : Fin M → Finset ℕ) (w : ℕ → ℝ),
      (∀ j p, p ∈ P j → 0 ≤ w p ∧ w p ≤ 1 / 2) →
      (∀ j, (∑ p ∈ P j, w p) ≤ C) →
      (∑ j, ((∑ p ∈ P j, w p) ^ (2 * (L + j.val) + 1) /
        ((2 * (L + j.val) + 1).factorial : ℝ)) / (∏ p ∈ P j, (1 - w p))) ≤ ε := by
  obtain ⟨L, hL⟩ := factorial_tail_uniform hC (mul_pos hε (Real.exp_pos (-2 * C)))
  refine ⟨L, ?_⟩
  intro M P w hw hbound
  have hV (j : Fin M) := exp_neg_bound_of_sum (P j) w (hw j) (hbound j)
  calc
    _ ≤ ∑ j : Fin M, (C ^ (2 * (L + j.val) + 1) /
        ((2 * (L + j.val) + 1).factorial : ℝ)) / Real.exp (-2 * C) := by
      apply sum_le_sum
      intro j _
      have hn : 0 ≤ ∑ p ∈ P j, w p := sum_nonneg (fun p hp => (hw j p hp).1)
      apply div_le_div₀ (by positivity) _ (Real.exp_pos _) (hV j)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn (hbound j) _) (by positivity)
    _ ≤ _ := by
      rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        C ^ (2 * (L + j) + 1) / ((2 * (L + j) + 1).factorial : ℝ)) M]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (hL M)

/-- Geometric prime blocks with these truncation ranks have bounded total
    multiplicative support, uniformly in the number of blocks. -/
theorem brun_geometric_budget (z : ℝ) (hz : 1 ≤ z) (L M : ℕ) :
    (∏ j : Fin M, FareyBrun.edge z j.val ^ (2 * (L + j.val) + 1)) ≤
      z ^ (8 * ((L : ℝ) + 1)) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  simp only [FareyBrun.edge, ← Real.exp_nat_mul, ← Real.exp_sum]
  rw [Real.rpow_def_of_pos hz0]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ j : Fin M, (2 * ((L : ℝ) + j.val) + 1) / 2 ^ j.val) ≤
      8 * ((L : ℝ) + 1) := by
    calc
      _ ≤ ∑ j : Fin M, ((L : ℝ) + 1) * ((2 * (j.val + 1 : ℝ)) / 2 ^ j.val) := by
        apply sum_le_sum
        intro j _
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) j.val)]
      _ ≤ _ := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
          (2 * (j + 1 : ℝ)) / 2 ^ j) M, mul_comm (8 : ℝ)]
        exact mul_le_mul_of_nonneg_left (weighted_geometric_budget M) (by positivity)
  calc
    _ = Real.log z * (∑ j : Fin M, (2 * ((L : ℝ) + j.val) + 1) / 2 ^ j.val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.log_nonneg hz)

end
end Dyadic2k.RI
