import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic

namespace OrdinaryPairInput
open Finset

theorem F_conv (X t : ℝ) (n : ℕ) (hn : 0 < n) :
    F X t n = ∑ d ∈ n.divisors, G X t d := by
  let v (p : ℕ) := Real.exp (-t * wt X p) - 1
  have he : F X t n = ∏ p ∈ n.primeFactors, (1 + v p) := by
    unfold F S
    rw [Finset.mul_sum, Real.exp_sum]
    exact prod_congr rfl fun p _ => by unfold v; ring
  rw [he, prod_one_add]
  symm
  unfold G
  rw [← sum_filter]
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn.ne')
  · intro d hd e he' eq
    exact (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2).symm.trans
      ((congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) eq).trans
        (Nat.prod_primeFactors_of_squarefree (mem_filter.mp he').2))
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hd : (∏ p ∈ s, p) ∣ ∏ p ∈ n.primeFactors, p :=
      prod_dvd_prod_of_subset _ _ _ hsub
    exact ⟨∏ p ∈ s, p, mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hd.trans n.prod_primeFactors_dvd, hn.ne'⟩,
      (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd hd⟩,
      Nat.primeFactors_prod fun _ hp => (Nat.mem_primeFactors.mp (hsub hp)).1⟩

private theorem factor_bound (X t : ℝ) (ht : 0 ≤ t) (p : ℕ) :
    |Real.exp (-t * wt X p) - 1| ≤ 1 := by
  have hw : 0 ≤ wt X p := by unfold wt; split <;> positivity
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hw)
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos (-t * wt X p)]

theorem G_bound (X t : ℝ) (ht : 0 ≤ t) (d : ℕ) : |G X t d| ≤ 1 := by
  unfold G
  split
  · rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p _ => factor_bound X t ht p)
  · simp

theorem G_div (X t : ℝ) (ht : 0 ≤ t) (p d : ℕ) (_hp : p.Prime) (hpd : p ∣ d) :
    |G X t d| ≤ |G X t (d/p)| := by
  by_cases hd : Squarefree d
  · have hdv := Nat.div_dvd_of_dvd hpd
    have hs := hd.squarefree_of_dvd hdv
    simp only [G, hd, hs, ↓reduceIte, Finset.abs_prod]
    exact prod_le_prod_of_subset_of_le_one₀ (Nat.primeFactors_mono hdv hd.ne_zero)
      (fun _ _ => abs_nonneg _) (fun i _ _ => factor_bound X t ht i)
  · simp [G, hd, abs_nonneg]

end OrdinaryPairInput
