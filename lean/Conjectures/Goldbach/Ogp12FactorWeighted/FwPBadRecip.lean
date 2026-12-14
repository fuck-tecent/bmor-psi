import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSelect
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPHarmonic

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset
open scoped Classical
noncomputable section

lemma fwBadRecip {R : ℕ} (hr : 1 ≤ R) {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R)
    {G : ℝ} (hg : 1 ≤ G) (hb : ∀ q ∈ Q, Badd (G^8) q) :
    G^4 * (∑ q ∈ Q, (1:ℝ)/q) ≤ (1 + Real.log R)^2 := by
  let L := 1 + Real.log R
  let S := (Icc 1 R).filter (fun d : ℕ => G^4 ≤ (d:ℝ))
  have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hr))
  have recBound :
      (∑ q ∈ Q, (1:ℝ)/q) ≤ ∑ d ∈ S, L / ((d:ℝ)^2) := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ d ∈ S, (if d^2 ∣ q then (1:ℝ)/q else 0) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨d,hd,hd'⟩ := hb q hq
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hq)
        have hdiv : d ∣ q := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hd'
        have hm : d ∈ S :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv h₁,
            (Nat.le_of_dvd h₁ hdiv).trans h₂⟩, (pow_le_pow_right₀ hg (by decide : 4 ≤ 8)).trans hd.le⟩
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun d : ℕ =>
          if d^2 ∣ q then (1:ℝ)/q else 0) (fun _ _ => by split <;> positivity) hm)
        simp [hd']
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun d hd => ?_
        have hdp := (mem_Icc.mp (mem_filter.mp hd).1).1
        rw [← sum_filter,← Nat.cast_pow]
        exact PDisp.multiples_sum hr (d^2) (one_le_pow₀ hdp) hs
  apply (mul_le_mul_of_nonneg_left recBound (by positivity : 0 ≤ G^4)).trans
  calc
    _ ≤ ∑ d ∈ S, L * ((1:ℝ)/d) := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
      refine (mul_le_mul_of_nonneg_right (mem_filter.mp hd).2 (by positivity : 0 ≤ L / (d:ℝ)^2)).trans_eq ?_
      field_simp
    _ ≤ _ := by
      rw [← mul_sum, sq]
      apply mul_le_mul_of_nonneg_left _ hL
      refine le_trans ?_ (PDisp.reciprocal_sum hr)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
