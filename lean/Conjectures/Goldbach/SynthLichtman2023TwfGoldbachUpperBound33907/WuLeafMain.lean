import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafNorm
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafDist

/-!
SPDX-License-Identifier: Apache-2.0

Weighted upper and signed lower estimates at a marked leaf. We apply
the pointwise sieve at positive complements, then combine the respective
distribution and mass estimates. Both signs allow the endpoint d = 2z.
-/

noncomputable section
namespace WuChen.Leaf

open Finset Filter WangSieve Dyadic2k.RI Mesh

variable {n N : ℕ} {xs : List ℕ} {η z d e : ℝ} {aL aU : ArithmeticFunction ℝ}

theorem sandwich (hN : 1 ≤ N) (hn : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η < z) (hs : SeedPair η e N aL aU) (hD : 1 < ⌊(N:ℝ)^d⌋₊)
    (hcut : ∀ p ∈ band η z N, p < ⌊(N:ℝ)^d⌋₊) :
    FIGold.upperSum N (leafLower n N xs η z d aL aU) ≤ target n N xs z ∧
      target n N xs z ≤ FIGold.upperSum N (leafUpper n N xs η z d aU) := by
  unfold FIGold.upperSum target
  constructor
  · refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
    exact (leaf_pointwise hN hn hx hη.le hs hcut hD
      (Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hk).1).2)).1
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
  exact (leaf_pointwise hN hn hx hη.le hs hcut hD
    (Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hk).1).2)).2

theorem weighted_upper (hz : 1/100000 ≤ z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (hd' : d ≤ 583/1000) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, z ≤ bot n i) (ht : ∀ i ∈ xs, top n i ≤ 1)
    (hdist : DistUpper n xs d z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      target n N xs z ≤ (Ideal.plus d z * (xs.map (wt n)).prod + ε) * base N := by
  have hpos : 0 < z := by linarith only [hz]
  obtain ⟨δ,hδ,hfinal⟩ := normalize hpos hx ht (Ideal.plus d z) hε
  obtain ⟨e,he,hmain⟩ := upper_closed hpos hz' hd hd' hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hηz := hη'.trans_le hz
  have hc := lt_min hηz hη'
  filter_upwards [hfinal, hmain e he le_rfl η hη hc, hseed, level_ready hpos hd,
    hdist (ε/2) (half_pos hε) η hη hc, eventually_ge_atTop 1]
    with N hf hm hs hdistr hd' hN heven
  obtain ⟨aL,aU,hpair⟩ := hs
  have hp := (sandwich hN hn hx hηz hpair hdistr.1 (hdistr.2 η)).2
  refine hp.trans ((hd' heven aU hpair.upper).trans ?_)
  rw [leafUpper_mass hN hn hx hηz hpair]
  exact hf _ (hm aL aU hpair _ le_rfl)

theorem weighted_lower (hz : 1/100000 ≤ z) (hz' : z ≤ 152/1000)
    (hd : 2*z ≤ d) (hd' : d ≤ 583/1000) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, z ≤ bot n i) (ht : ∀ i ∈ xs, top n i ≤ 1)
    (hdist : DistLower n xs d z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      -target n N xs z ≤ (Ideal.minus d z * (xs.map (wt n)).prod + ε) * base N := by
  have hpos : 0 < z := by linarith only [hz]
  obtain ⟨δ,hδ,hfinal⟩ := normalize hpos hx ht (Ideal.minus d z) hε
  obtain ⟨e,he,hmain⟩ := lower_closed hpos hz' hd hd' hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hηz := hη'.trans_le hz
  have hc := lt_min hηz hη'
  filter_upwards [hfinal, hmain e he le_rfl η hη hc, hseed, level_ready hpos hd,
    hdist (ε/2) (half_pos hε) η hη hc, eventually_ge_atTop 1]
    with N hf hm hs hdistr hd' hN heven
  obtain ⟨aL,aU,hpair⟩ := hs
  have hp := (sandwich hN hn hx hηz hpair hdistr.1 (hdistr.2 η)).1
  refine (neg_le_neg ((hd' heven aL aU hpair.lower hpair.upper).trans hp)).trans ?_
  rw [leafLower_mass hN hn hx hηz hpair,
    show ∀ A B : ℝ, -(A-B) = -A+B from fun A B => by ring, ← mul_neg, ← mul_neg]
  have hu := hm aL aU hpair _ le_rfl
  rw [show -Ideal.minus d z - δ = -(Ideal.minus d z + δ) by ring, neg_mul, neg_div] at hu
  have hu' := neg_le_neg hu
  rw [neg_neg] at hu'
  exact hf _ hu'

end WuChen.Leaf
end
