import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes

namespace Conjectures.Goldbach.AlpogeAquilaHighRank

noncomputable def Sfun (N : ℕ) : ℝ :=
  2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))

noncomputable def Dfun (N n : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
    max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ))

noncomputable def hingeInt (N n : ℕ) : ℝ :=
  ∫ z in (1 / 100 : ℝ)..(99 / 100 : ℝ), |Dfun N n z|

noncomputable def sinProd (N m n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors,
    4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2

noncomputable def dyadicBlock (N j n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), sinProd N m n / ((m : ℝ) ^ 4)

lemma Sfun_eq_primes_Sfun (N : ℕ) :
    Sfun N = AlpogeAquilaHingeAux.Sfun N := by
  rfl

lemma one_le_Sfun (N : ℕ) : 1 ≤ Sfun N :=
  AlpogeAquilaHingeAux.one_le_Sfun N

lemma Sfun_pos (N : ℕ) : 0 < Sfun N :=
  lt_of_lt_of_le zero_lt_one (one_le_Sfun N)

lemma sinProd_nonneg (N m n : ℕ) : 0 ≤ sinProd N m n := by
  unfold sinProd
  exact Finset.prod_nonneg fun p _ => by positivity

lemma dyadicBlock_nonneg (N j n : ℕ) : 0 ≤ dyadicBlock N j n := by
  unfold dyadicBlock
  exact Finset.sum_nonneg fun m _ => div_nonneg (sinProd_nonneg N m n) (by positivity)

lemma sinProd_le_four_pow (N m n : ℕ) : sinProd N m n ≤ (4 : ℝ) ^ n.primeFactors.card := by
  unfold sinProd
  induction n.primeFactors using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ' (4 : ℝ) s.card]
    have h2 : 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 ≤ 4 := by
      have hs := Real.sin_sq_le_one (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))
      linarith
    have h3 : 0 ≤ ∏ q ∈ s, 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (q : ℝ) / Real.log (N : ℝ))) ^ 2 :=
      Finset.prod_nonneg fun q _ => by positivity
    exact mul_le_mul h2 ih h3 (by norm_num)

end Conjectures.Goldbach.AlpogeAquilaHighRank
