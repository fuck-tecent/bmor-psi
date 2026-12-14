import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowSavings
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from modules below under
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach

Finite expansion of the switched sieve. The divisor reindexing is adapted
from Goldbach-Proofs, Apache-2.0,
PortWangSieveS1BaseCountLowerPremise/UpperWeights.lean (upper_divisorSum).
The expansion here counts ordered triples, with no Mangoldt weight.
-/
noncomputable section
namespace ChenBox
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding DirichletGRH
open scoped Classical
variable {k L : ℕ} {w : ArithmeticFunction ℝ}

def tailMods (k L : ℕ) := (oddInterval (cutoff k) (level k)).filter fun r => Nat.Coprime L r

theorem split_error (k L : ℕ) (c err : ℕ → ℝ) :
    weightedError (mods (level k) L) c err =
      weightedError (mods (cutoff k) L) c err + weightedError (tailMods k L) c err := by
  have hd : Disjoint (mods (cutoff k) L) (tailMods k L) := by
    refine disjoint_left.mpr fun r hr hr' => ?_
    have h₁ := (mem_mods.mp hr).1.1.2
    have h₂ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr').1).1).1
    exact h₂.not_ge h₁
  have hu : mods (level k) L = mods (cutoff k) L ∪ tailMods k L := by
    ext r
    have h := cutoff_le_level k
    simp only [mods, tailMods, oddInterval, mem_union, mem_filter, mem_Ioc]
    grind
  unfold weightedError
  rw [hu, sum_union hd]

theorem odd_mass_mods (k : ℕ) (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) :
    oddTotientMass (level k) w = ∑ r ∈ mods (level k) L, w r / r.totient := by
  symm
  apply sum_subset
  · intro r hr
    obtain ⟨⟨⟨hr₀,hr₁⟩,ho⟩,_⟩ := mem_mods.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr₀,hr₁⟩,ho⟩
  · intro r hr hn
    obtain ⟨h,ho⟩ := mem_filter.mp hr
    have hw : w r = 0 := by
      by_contra hne
      exact hn (mem_mods.mpr ⟨⟨⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2⟩,ho⟩,hc _ hne⟩)
    rw [hw,zero_div]

theorem divisor_sum_mods (hs : Supported (level k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) {n : ℕ} (hn : n < L) :
    divisorSum w (L-n) = ∑ r ∈ mods (level k) L,
      w r * (if n % r = L % r then 1 else 0) := by
  have hiff (r : ℕ) : r ∣ L-n ↔ n % r = L % r := (Nat.modEq_iff_dvd' hn.le).symm
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  apply sum_congr_of_eq_on_inter
  · intro r hr hn'
    by_contra hne
    have hsup : Odd r ∧ r ≤ level k := Classical.byContradiction fun h => hne (hs r h)
    exact hn' <| mem_filter.mpr ⟨mem_mods.mpr
      ⟨⟨⟨Nat.pos_of_mem_divisors hr,hsup.2⟩,hsup.1⟩,hc _ hne⟩,
        (hiff r).mp (Nat.dvd_of_mem_divisors hr)⟩
  · intro r hr hn'
    exact False.elim (hn' (Nat.mem_divisors.mpr
      ⟨(hiff r).mpr (mem_filter.mp hr).2, Nat.sub_ne_zero_of_lt hn⟩))
  · exact fun _ _ _ => rfl

namespace Box
variable (B : Box k L)

theorem product_le {t : ℕ × ℕ × ℕ} (ht : t ∈ B.pool) :
    t.1*t.2.1*t.2.2 ≤ B.X₁*B.X₂*B.X₃ := by
  obtain ⟨h₁,h₂₃⟩ := mem_product.mp ht
  obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp h₁).1).2 (mem_Ioc.mp (mem_filter.mp h₂).1).2)
    (mem_Ioc.mp (mem_filter.mp h₃).1).2

def action (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ B.pool, divisorSum w (L - t.1*t.2.1*t.2.2)

theorem hits_le (hp : ∀ m : ℕ, (L:ℝ)^(19/100:ℝ) < (m:ℝ) →
    (if m.Prime then (1:ℝ) else 0) ≤ divisorSum w m) :
    (B.hits.card:ℝ) ≤ B.action w := by
  calc
    _ = ∑ t ∈ B.pool, if (L-t.1*t.2.1*t.2.2).Prime then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp [hits]
    _ ≤ _ := sum_le_sum fun t ht =>
      hp _ (B.gap.trans_le (Nat.cast_le.mpr (Nat.sub_le_sub_left (B.product_le ht) L)))

theorem action_residue (hs : Supported (level k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) :
    B.action w = ∑ r ∈ mods (level k) L, w r * B.residue r := by
  calc
    _ = ∑ t ∈ B.pool, ∑ r ∈ mods (level k) L,
        w r * (if t.1*t.2.1*t.2.2 % r = L % r then 1 else 0) :=
      sum_congr rfl fun _ ht => divisor_sum_mods hs hc ((B.product_le ht).trans_lt B.inside)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← mul_sum, pool, sum_product]
      simp only [sum_product, residue]

theorem expansion (hs : Supported (level k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d) :
    B.action w = (B.pool.card:ℝ) * oddTotientMass (level k) w +
      (weightedError (mods (level k) L) w B.loss +
        (weightedError (mods (cutoff k) L) w B.err + weightedError (tailMods k L) w B.err)) := by
  rw [← split_error, B.action_residue hs hc, odd_mass_mods k hc]
  unfold weightedError
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  unfold loss
  ring

theorem upper_of_weight {σ : ℕ → ℝ} (hcut : budget k 21 + budget k 21 + budget k 21 ≤ budget k 20)
    (hs : Supported (level k) w) (hc : ∀ d, w d ≠ 0 → Nat.Coprime L d)
    (hp : ∀ m : ℕ, (L:ℝ)^(19/100:ℝ) < (m:ℝ) →
      (if m.Prime then (1:ℝ) else 0) ≤ divisorSum w m)
    (hm : oddTotientMass (level k) w ≤ B.rate * σ L / Real.log L)
    (he : |weightedError (mods (level k) L) w B.loss| ≤ budget k 21)
    (hl : |weightedError (mods (cutoff k) L) w B.err| ≤ budget k 21)
    (hh : |weightedError (tailMods k L) w B.err| ≤ budget k 21) :
    (B.hits.card:ℝ) ≤ B.rate * σ L * (B.pool.card:ℝ) / Real.log L + budget k 20 := by
  refine (B.hits_le hp).trans ?_
  rw [B.expansion hs hc]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B.pool.card)).trans_eq (by ring)
  · rw [← add_assoc]
    exact (add_le_add (add_le_add (abs_le.mp he).2 (abs_le.mp hl).2) (abs_le.mp hh).2).trans hcut

end Box
end ChenBox
end
