import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Setup

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/TripleDef.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Prime triples for the switched sieve

The three positions are distinguished, including when two primes coincide.
The factor 1001/1000 allows rounding at the ends of the geometric boxes.
-/

noncomputable section
namespace HBFixedSieve

def tripleSet (H : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 H) ×ˢ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 H))).filter fun t =>
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
    (H : ℝ) ^ ((1 : ℝ) / 4) ≤ t.1 ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ t.2.1 ∧
    (H : ℝ) ^ ((1 : ℝ) / 4) ≤ t.2.2 ∧
    ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) ≤ (1001 / 1000 : ℝ) * H / 4

theorem mem_tripleSet {H a b c : ℕ} :
    (a, b, c) ∈ tripleSet H ↔ a.Prime ∧ b.Prime ∧ c.Prime ∧
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ a ∧ (H : ℝ) ^ ((1 : ℝ) / 4) ≤ b ∧
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ c ∧
      ((a * b * c : ℕ) : ℝ) ≤ (1001 / 1000 : ℝ) * H / 4 := by
  simp only [tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨ha, hb, hc, _, _, _, hprod⟩ := h
  have hle : a * b * c ≤ H := by
    exact_mod_cast hprod.trans (show (1001 / 1000 : ℝ) * H / 4 ≤ H by
      linarith [Nat.cast_nonneg (α := ℝ) H])
  have hab : a * b ≤ H := (Nat.le_mul_of_pos_right _ hc.pos).trans hle
  exact ⟨⟨ha.one_le, (Nat.le_mul_of_pos_right _ hb.pos).trans hab⟩,
    ⟨hb.one_le, (Nat.le_mul_of_pos_left _ ha.pos).trans hab⟩,
    ⟨hc.one_le, (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha.pos hb.pos)).trans hle⟩⟩

end HBFixedSieve
