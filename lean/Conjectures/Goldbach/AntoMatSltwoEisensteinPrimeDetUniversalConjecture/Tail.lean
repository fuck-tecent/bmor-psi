import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Spectrum
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Euler

/-! Choosing a fixed progression so its complementary weighted mass is small. -/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis

lemma residue_nn (n : ℕ) : 0 ≤ residue n := by unfold residue;positivity

theorem light_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ W : ℕ in atTop, ∀ m Q : ℕ, W.factorial ∣ m →
      ∑ b ∈ (tors K (modulus m Q)).erase 0, cost b ≤ ε := by
  have hs : Summable residue := by
    simpa only [residue, mul_one_div] using!
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (1+1/32:ℝ))).mul_left 8
  have ht : Tendsto (fun W => Real.exp ((∑' n, residue n) - ∑ n ∈ range W, residue n))
      atTop (𝓝 1) := by
    simpa only [sub_self,Real.exp_zero] using
      (tendsto_const_nhds (x:=(∑' n, residue n)) |>.sub hs.hasSum.tendsto_sum_nat).rexp
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : (1:ℝ) < 1+ε))] with W hW
  intro m Q hw
  have hd : Disjoint (missing m Q) (range W) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact (not_lt_of_ge (modulus_large hw hp).le) (mem_range.mp hp')
  have hsum : ∑ p ∈ missing m Q, residue p ≤ (∑' n, residue n) - ∑ p ∈ range W, residue p := by
    rw [le_sub_iff_add_le,← sum_union hd]
    exact hs.sum_le_tsum _ (fun n _ => residue_nn n)
  have hu : mass (modulus m Q) ≤ 1 + ε :=
    (mass_bound (S:=missing m Q) (fun _ hp => missing_prime hp)).trans
      ((Real.exp_le_exp.mpr hsum).trans hW.le)
  rw [mass,← add_sum_erase _ _ (zero_mem_tors K (modulus_pos m Q)),cost_zero] at hu
  exact le_of_add_le_add_left hu

end SLEis
end
