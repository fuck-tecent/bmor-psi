import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Cstar

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/ExplicitDensity.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# A numerical lower bound for the sieve constant

Including every integer in place of the primes decreases the product.
The extra factors make the product telescope.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter

private theorem product_floor (n : ℕ) (hn : 6 ≤ n) :
    5/6 * ((n:ℝ) / (n-1:ℝ)) ≤
      ∏ p ∈ (Icc 7 n).filter Nat.Prime, (1 - 1 / ((p:ℝ) - 1)^2) := by
  rw [prod_filter]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    have h₀ : (0:ℝ) < n := by linarith
    have h₁ : (0:ℝ) < n-1 := by linarith
    have hi : Icc 7 (n+1) = insert (n+1) (Icc 7 n) := by
      ext p
      simp only [mem_Icc,mem_insert]
      omega
    have hp : (0:ℝ) ≤ 1 - 1/(n:ℝ)^2 := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    have hb : 1 - 1/(n:ℝ)^2 ≤ (if (n+1).Prime then 1 - 1/(n:ℝ)^2 else 1) := by
      split
      · exact le_rfl
      · exact sub_le_self _ (by positivity)
    rw [hi,prod_insert (by simp),Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    calc
      _ = (1 - 1/(n:ℝ)^2) * (5/6 * ((n:ℝ) / (n-1:ℝ))) := by field_simp; ring
      _ ≤ _ := mul_le_mul hb ih (by positivity) (hp.trans hb)

theorem cstar_floor : (5:ℝ)/6 ≤ Cstar := by
  refine ge_of_tendsto Cstar_limit ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h : (6:ℝ) ≤ n := by exact_mod_cast hn
  exact (le_mul_of_one_le_right (by norm_num : 0 ≤ (5:ℝ)/6)
    ((one_le_div (by linarith : (0:ℝ) < n-1)).mpr (by linarith))).trans (product_floor n hn)

def sieveDensity : ℝ := 30 / 8 * Cstar / 32

theorem density_floor : (1:ℝ)/350 * 2 ≤ 59/1000 * sieveDensity := by
  unfold sieveDensity
  linarith only [cstar_floor]

theorem density_pos : 0 < sieveDensity := by
  unfold sieveDensity
  have := Cstar_pos
  positivity

end HBFixedSieve
