import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Setup

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/RankOne.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Small multiplicative orders for the three individual bases

The prime factor count is adapted from coh2noob's
`GuptaMurty1984ArtinPrimitiveRootFiniteSet`, revision
5e70e15cc55e742423faec38f645aa45532c6657 (Apache-2.0).
A positive order `d` forces the prime to divide `a^d - 1`. For each of
the three bases this integer has at most `3*d` distinct prime factors.
-/

noncomputable section
namespace HBFixedSieve
open Filter

/-- Any fixed power strictly below one is negligible on the sieve scale. -/
theorem eventually_const_rpow_le_mass (C : ℝ) {θ : ℝ} (hθ : θ < 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ)^θ ≤ ε * mass X := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hθ)).const_mul_left C).bound he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with X hX h1
  have h1' : (1 : ℝ) < X := by exact_mod_cast h1
  have h0 := zero_lt_one.trans h1'
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 (1 - θ))] at hX
  rw [mass, ← mul_div_assoc, le_div_iff₀ (pow_pos (Real.log_pos h1') 2)]
  calc
    _ = C * (Real.log X)^2 * (X : ℝ)^θ := by ring
    _ ≤ ε * (X : ℝ)^(1 - θ) * (X : ℝ)^θ :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hX) (Real.rpow_nonneg h0.le _)
    _ = ε * X := by rw [mul_assoc, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]

theorem primeFactors_card_of_le_pow {n k : ℕ} (hn : 0 < n) (h : n ≤ 2^k) :
    n.primeFactors.card ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _r ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ r ∈ n.primeFactors, r :=
      Finset.prod_le_prod fun _ hr => (Nat.prime_of_mem_primeFactors hr).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ _ := h

private lemma factor_count (i : Fin 3) {d : ℕ} (hd : 0 < d) :
    (base i ^ d - 1).primeFactors.card ≤ 3 * d := by
  have hp : 1 < base i ^ d := Nat.one_lt_pow hd.ne' (base_prime i).one_lt
  apply primeFactors_card_of_le_pow (Nat.sub_pos_of_lt hp)
  rw [pow_mul]
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left ((base_le i).trans (by decide)) d)

private lemma factor_mem {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (i : Fin 3) :
    let d := orderOf (base i : ZMod p)
    0 < d ∧ p ∈ (base i ^ d - 1).primeFactors := by
  let : Fact p.Prime := ⟨hp⟩
  intro d
  have hd : 0 < d :=
    Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one (base_ne_zero hp5 i)) (by omega)
  have ha : 1 < base i ^ d := Nat.one_lt_pow hd.ne' (base_prime i).one_lt
  refine ⟨hd, Nat.mem_primeFactors.mpr ⟨hp, ?_, (Nat.sub_pos_of_lt ha).ne'⟩⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha.le, Nat.cast_pow, Nat.cast_one]
  exact sub_eq_zero.mpr (pow_orderOf_eq_one _)

/-- Cover the exceptions by the prime factors arising from each possible order. -/
theorem rank_one_card (X : ℕ) (δ : ℝ) :
    (exception X (smallOne X δ)).card ≤ 9 * ⌊sizeOne X δ⌋₊ ^ 2 := by
  classical
  let K := ⌊sizeOne X δ⌋₊
  let I := (Finset.univ : Finset (Fin 3)) ×ˢ Finset.Ioc 0 K
  let P (t : Fin 3 × ℕ) := (base t.1 ^ t.2 - 1).primeFactors
  have hsub : exception X (smallOne X δ) ⊆ I.biUnion P := by
    intro p hp
    obtain ⟨_, hprime, hp5, i, hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd, hfac⟩ := factor_mem hprime hp5 i
    refine Finset.mem_biUnion.mpr ⟨(i, orderOf (base i : ZMod p)), ?_, hfac⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mpr ⟨hd, Nat.le_floor hi⟩⟩
  have hI : I.card = 3 * K := by simp [I]
  calc
    _ ≤ (I.biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ I, (P t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ I, 3 * K := by
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨h0, hK⟩ := Finset.mem_Ioc.mp (Finset.mem_product.mp ht).2
      exact (factor_count t.1 h0).trans (Nat.mul_le_mul_left _ hK)
    _ = 9 * K ^ 2 := by rw [Finset.sum_const, hI, smul_eq_mul]; ring

theorem rank_one {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/10) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((exception X (smallOne X δ)).card : ℝ) ≤ ε * mass X := by
  have hθ : (1 / 2 - δ) * (2 : ℝ) < 1 := by linarith
  filter_upwards [eventually_const_rpow_le_mass 9 hθ ε he, eventually_ge_atTop 1] with X hX h1
  have h1' : (1 : ℝ) ≤ X := by exact_mod_cast h1
  have hs : 1 ≤ sizeOne X δ := Real.one_le_rpow h1' (by linarith)
  have hs' : (sizeOne X δ)^2 = (X : ℝ)^((1/2 - δ) * (2 : ℝ)) := by
    rw [sizeOne, ← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  calc
    _ ≤ 9 * (⌊sizeOne X δ⌋₊ : ℝ)^2 := by exact_mod_cast rank_one_card X δ
    _ ≤ 9 * (sizeOne X δ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
        (zero_le_one.trans hs)) 2) (by norm_num)
    _ ≤ _ := by rw [hs']; exact hX

end HBFixedSieve
