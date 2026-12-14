import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.Elements

/-! Project an additive energy onto divisibility after clearing all denominators. -/

open Finset
noncomputable section
namespace Slope

theorem hits_nonneg (k : ℕ) (A : Finset ℕ) (d : ℕ) (c : ℤ) :
    0 ≤ hits k A d c := by
  unfold hits
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem energy_nonneg (k : ℕ) (A : Finset ℕ) {d : ℕ} (f : ℕ → ZMod d) :
    0 ≤ energy k A f := by
  unfold energy
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

private theorem clear_sum {k D d : ℕ} {A : Finset ℕ} {f : ℕ → ZMod D}
    {a : ℕ} {c : ℤ}
    (hf : ∀ u ∈ A, (a : ZMod d) * u * ZMod.cast (f u) = (c : ZMod d))
    {z : Fin k → ℕ} (hz : z ∈ vec k A) :
    (a : ZMod d) * den z * (∑ i, ZMod.cast (f (z i))) = (c : ZMod d) * num z := by
  unfold num
  rw [Nat.cast_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hden : den z = z i * ∏ j ∈ univ.erase i, z j := (mul_prod_erase univ z hi).symm
  rw [hden, Nat.cast_mul, ← hf (z i) (Fintype.mem_piFinset.mp hz i)]
  ring

theorem energy_le_hits {k D d : ℕ} (hd : d ∣ D) (A S : Finset ℕ) (hAS : A ⊆ S)
    (f : ℕ → ZMod D) (a : ℕ) (c : ℤ)
    (hf : ∀ u ∈ A, (a : ZMod d) * u * ZMod.cast (f u) = (c : ZMod d)) :
    energy k A f ≤ hits k S d c := by
  have hs : vec k A ⊆ vec k S := by
    intro z hz
    exact Fintype.mem_piFinset.mpr fun i => hAS (Fintype.mem_piFinset.mp hz i)
  calc
    energy k A f ≤ hits k A d c := by
      unfold energy hits
      refine sum_le_sum fun z hz => sum_le_sum fun w hw => ?_
      split_ifs with h h' h'
      · exact le_rfl
      · exfalso
        apply h'
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
        have hcast := congrArg (ZMod.castHom hd (ZMod d)) h
        simp only [map_sum, ZMod.castHom_apply] at hcast
        simp only [diff, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        rw [mul_sub, ← mul_assoc, ← mul_assoc (c : ZMod d),
          ← clear_sum hf hz, ← clear_sum hf hw, hcast]
        ring
      · exact zero_le_one
      · exact le_rfl
    _ ≤ hits k S d c := by
      unfold hits
      refine le_trans (sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg
        (f := fun w => if (d : ℤ) ∣ c * diff z w then (1 : ℝ) else 0)
        hs (fun _ _ _ => by split <;> norm_num)) ?_
      exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sum_nonneg fun _ _ => by
        split <;> norm_num

end Slope
end
