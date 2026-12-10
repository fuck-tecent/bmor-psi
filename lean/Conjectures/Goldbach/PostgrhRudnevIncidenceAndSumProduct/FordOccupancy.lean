import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Fin.Basic
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordCyclic

namespace Conjectures.Goldbach.Ford

open Finset Fin.NatCast

/-- A word with k letters records k labeled choices of a prime block. -/
def blockCount {k : ℕ} (w : Fin k → Fin k) (i : Fin k) : ℕ :=
  (univ.filter (fun t => w t = i)).card

private theorem total_blockCount {k : ℕ} (w : Fin k → Fin k) :
    ∑ i, blockCount w i = k := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := univ) (f := w)
    (fun _ _ => mem_univ _)
  simpa only [blockCount, card_univ, Fintype.card_fin] using h.symm

noncomputable def blockFactor {k : ℕ} [NeZero k] (b : Fin k → ℕ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ b (i : Fin k) / 2

private theorem blockFactor_period {k : ℕ} [NeZero k] (b : Fin k → ℕ) (i : ℕ) :
    blockFactor b (k + i) = blockFactor b i := by simp [blockFactor]

private theorem blockFactor_product {k : ℕ} [NeZero k] (b : Fin k → ℕ) (hb : ∑ i, b i = k) :
    ∏ i ∈ range k, blockFactor b i = 1 := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp [blockFactor, prod_div_distrib, prod_pow_eq_pow_sum, hb]

private theorem reciprocal_sum_one {k : ℕ} [NeZero k] (w : Fin k → Fin k) :
    ∑ j ∈ range k, 1 / cyclicProductSum (blockFactor (blockCount w)) k j = 1 := by
  have h := cyclic_reciprocal_bounds (r := k) (Nat.pos_of_ne_zero (NeZero.ne k))
    (x := blockFactor (blockCount w)) (fun i => by dsimp [blockFactor]; positivity)
    (blockFactor_period _)
  rw [blockFactor_product _ (total_blockCount w)] at h
  simpa using le_antisymm h.2 h.1

private def shiftWord {k : ℕ} [NeZero k] (j : ℕ) : Equiv.Perm (Fin k → Fin k) :=
  Equiv.piCongrRight (fun _ => Equiv.subRight (j : Fin k))

private theorem shifted_cost {k : ℕ} [NeZero k] (w : Fin k → Fin k) (j : ℕ) :
    cyclicProductSum (blockFactor (blockCount (shiftWord j w))) k 0 =
      cyclicProductSum (blockFactor (blockCount w)) k j := by
  have hf (i : ℕ) :
      blockFactor (blockCount (shiftWord j w)) i = blockFactor (blockCount w) (j+i) := by
    unfold blockFactor blockCount
    rw [Nat.cast_add]
    congr 3
    ext t
    simp only [mem_filter, mem_univ, true_and]
    change w t - j = (i : Fin k) ↔ w t = (j : Fin k) + i
    rw [sub_eq_iff_eq_add, add_comm]
  simp only [cyclicProductSum, zero_add, hf]

/-- The exact unrestricted average in Ford's equation (2.10), with labeled choices.
Each multiplicity vector b occurs k factorial divided by the product of its block factorials. -/
theorem unrestricted_word_mass (k : ℕ) [NeZero k] :
    (k : ℝ) * (∑ w : Fin k → Fin k, 1 / cyclicProductSum (blockFactor (blockCount w)) k 0) =
      (k : ℝ)^k := by
  let cost (w : Fin k → Fin k) (j : ℕ) := 1 / cyclicProductSum (blockFactor (blockCount w)) k j
  have hshift (j : ℕ) : ∑ w, cost w j = ∑ w, cost w 0 := by
    calc
      _ = ∑ w, cost (shiftWord j w) 0 := sum_congr rfl (fun w _ => by simp [cost, shifted_cost])
      _ = _ := Equiv.sum_comp (shiftWord j) (fun w => cost w 0)
  calc
    _ = ∑ _ ∈ range k, ∑ w, cost w 0 := by simp [cost]
    _ = ∑ j ∈ range k, ∑ w, cost w j := sum_congr rfl (fun j _ => (hshift j).symm)
    _ = ∑ w, ∑ j ∈ range k, cost w j := sum_comm
    _ = ∑ _ : Fin k → Fin k, (1:ℝ) := sum_congr rfl (fun w _ => reciprocal_sum_one w)
    _ = _ := by simp

end Conjectures.Goldbach.Ford
