import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuCountTransfer
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuSingularTail

open Finset WuCountTransfer

namespace WuFullSeries

private theorem odd_product :
    (∏' p : Nat.Primes, if 2 < p.val then 1 - 1 / ((p.val : ℝ) - 1) ^ 2 else 1) =
      ∏' p : {n : ℕ // n.Prime ∧ 2 < n}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
  let embed (p : {n : ℕ // n.Prime ∧ 2 < n}) : Nat.Primes := ⟨p.val, p.property.1⟩
  let f (p : Nat.Primes) : ℝ := if 2 < p.val then 1 - 1 / ((p.val : ℝ) - 1) ^ 2 else 1
  have inj : Function.Injective embed := fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)
  have support : Function.mulSupport f ⊆ Set.range embed := by
    intro p hp
    by_cases ho : 2 < p.val
    · exact ⟨⟨p.val, p.property, ho⟩, Subtype.ext rfl⟩
    · exact (hp (by simp [f, ho])).elim
  calc
    _ = ∏' p, f (embed p) := (inj.tprod_eq support).symm
    _ = _ := tprod_congr fun p => by simp [embed, f, p.property.2]

/-- Comparison valid for every positive integer and every truncation at least three. -/
theorem trunc_le_full (N P : ℕ) (hN : 0 < N) (hP : 3 ≤ P) :
    ((P : ℝ) - 1) / P * truncSeries N P ≤ fullSeries N := by
  let A := (Icc 3 P).filter (fun p : ℕ => p.Prime ∧ p ∣ N)
  let B := (range (N+1)).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ p ∣ N)
  let d (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hAB : A ⊆ B := by
    intro p hp
    obtain ⟨hpI, hprime, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hN hd)),
      hprime, (mem_Icc.mp hpI).1, hd⟩
  have dlarge (p : ℕ) (hp : p ∈ B) : 1 ≤ d p := by
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.2.1
    unfold d
    rw [one_le_div (by linarith)]
    linarith
  have dpos (p : ℕ) (hp : p ∈ A) : 0 ≤ d p := zero_le_one.trans (dlarge p (hAB hp))
  have divisor := prod_le_prod_of_subset_of_one_le₀ (f := d) hAB dpos (fun p hp _ => dlarge p hp)
  have euler := WuSingularTail.prime_product_lower P hP
  rw [odd_product] at euler
  have efpos : 0 ≤ ∏' p : {n : ℕ // n.Prime ∧ 2 < n}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
    apply tprod_nonneg
    intro p
    have hp : (3 : ℝ) ≤ p.val := by exact_mod_cast p.property.2
    have hsq : (1 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith [sq_nonneg ((p.val : ℝ) - 2)]
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
  unfold fullSeries truncSeries
  have hdec₁ : (fun p : ℕ => Classical.propDecidable p.Prime) =
      (inferInstance : DecidablePred Nat.Prime) := Subsingleton.elim _ _
  have hdec₂ : (fun p : ℕ => Classical.propDecidable (p.Prime ∧ p ∣ N)) =
      (inferInstance : DecidablePred (fun p : ℕ => p.Prime ∧ p ∣ N)) := Subsingleton.elim _ _
  rw [hdec₁, hdec₂]
  rw [← mul_assoc]
  exact mul_le_mul euler divisor (prod_nonneg dpos) efpos

theorem cutoff_lower (N : ℕ) (hN : 512 ≤ N) (hP : 1000 ≤ cutoff N) :
    (999 / 1000 : ℝ) * truncSeries N (cutoff N) ≤ fullSeries N := by
  have hp : (1000 : ℝ) ≤ cutoff N := by exact_mod_cast hP
  have hfrac : (999 / 1000 : ℝ) ≤ ((cutoff N : ℝ) - 1) / (cutoff N : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (mul_le_mul_of_nonneg_right hfrac (trunc_nonneg _ _)).trans
    (trunc_le_full _ _ (by omega) (by omega))

/-- The ordinary count with coefficient 0.837 implies the exact frozen statement. -/
theorem of_ordinary_0837
    (hcount : ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (837 / 1000 : ℝ) * (fullSeries N * N / Real.log N ^ 2) ≤ ((ordinary N).card : ℝ)) :
    FrozenCount :=
  of_count_0837 hcount cutoff_lower

end WuFullSeries
