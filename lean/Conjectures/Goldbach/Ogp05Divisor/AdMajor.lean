import Conjectures.Goldbach.Ogp05Divisor.AdUnit

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

/-- The first term budgets the boundary errors over all congruences.
The second term pays for stopping the recursive expansion at depth k. -/
def major (X : ℝ) (s : Finset G) (q : G) (k : ℕ) :=
  edge X * ((s.card : ℝ) + 1)^k +
  2 * (π * X / N q) * exp ((∑ p ∈ s, 1 / N p)/25) / 2^k

lemma at_zero {X : ℝ} (hx : 0 ≤ X) (s : Finset G) (q : G) :
    edge X + 2 * (π * X / N q) ≤ major X s q 0 := by
  simp only [major, pow_zero, div_one, mul_one]
  have hh : 0 ≤ ∑ p ∈ s, 1 / N p :=
    sum_nonneg fun p _ => div_nonneg zero_le_one (N_nn p)
  have hn := N_nn q
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by positivity)))

lemma at_empty {X : ℝ} (hx : 0 ≤ X) (q : G) (k : ℕ) : edge X ≤ major X ∅ q k := by
  have hn := N_nn q
  simp only [major, card_empty, Nat.cast_zero, zero_add, one_pow, mul_one]
  exact le_add_of_nonneg_right (by positivity)

lemma step_edge {E n : ℝ} (he : 0 ≤ E) (hn : 1 ≤ n) (k : ℕ) :
    E * n^(k+1) + 1/50 * (E * n^k) ≤ E * (n+1)^(k+1) := by
  have hn' : 0 ≤ n := by linarith
  rw [pow_succ, pow_succ]
  have hm := pow_le_pow_left₀ hn' (show n ≤ n+1 by linarith) k
  calc
    _ ≤ E * (n^k * (n+1)) := by nlinarith [mul_nonneg he (pow_nonneg hn' k)]
    _ ≤ _ := by gcongr

lemma step_tail {D L P : ℝ} (hd : 0 ≤ D) (_hp : 0 < P) (k : ℕ) :
    2 * D * exp (L / 25) / 2^(k+1) +
      1 / 50 * (2 * (D / P) * exp (L / 25) / 2^k) ≤
    2 * D * exp ((1 / P + L) / 25) / 2^(k+1) := by
  rw [add_div, exp_add, pow_succ]
  calc
    _ = 2 * D * (((1/P)/25+1) * exp (L / 25)) / (2^k * 2) := by ring
    _ ≤ _ := by
      have := add_one_le_exp (1/P/25)
      gcongr

set_option maxHeartbeats 500000 in
lemma step_major {X : ℝ} (hx : 0 ≤ X) {s : Finset G} {q p : G}
    (hp : p ∉ s) (hpr : IsPrimaryPrime p) (k : ℕ) :
    major X s q (k+1) + 1/100 * major X s (q*p) k + 1/100 * major X s (q*p) k
      ≤ major X (insert p s) q (k+1) := by
  have hn := N_nn q
  have ha := step_edge (show 0 ≤ edge X by unfold edge; positivity)
    (show 1 ≤ (s.card:ℝ) + 1 by simp) k
  have hb := step_tail (L := ∑ p ∈ s, 1 / N p)
    (show 0 ≤ π * X / N q by positivity) (N_pos hpr.2.ne_zero) k
  simp only [major, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, sum_insert hp, N_mul,
    ← div_div]
  linarith only [ha,hb]

end Sieve
end Dv05Aux
