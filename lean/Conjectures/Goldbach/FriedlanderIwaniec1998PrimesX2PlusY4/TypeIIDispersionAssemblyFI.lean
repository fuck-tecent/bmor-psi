import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDecouplingFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionPreCSFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01FI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-- The remaining Jacobi terms above the small divisor cutoff. -/
def LargeDDispersionBoundFI : Prop :=
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            |∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)| ≤
            (7 / 16 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))

private lemma splitDivisorsFI (s : Finset ℕ) (B : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ s.filter (fun d => 1 < d), f d =
      (∑ d ∈ s.filter (fun d => 1 < d ∧ d ≤ B), f d) +
      (∑ d ∈ s.filter (fun d => 1 < d ∧ B < d), f d) := by
  have h := Finset.sum_filter_add_sum_filter_not (s.filter (fun d => 1 < d))
    (fun d => d ≤ B) f
  simpa only [Finset.filter_filter, not_le] using h.symm

set_option maxHeartbeats 800000 in
private lemma splitDensitiesFI (x δ : ℝ) (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ) :
    (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                (fullDensS2 (P0Clean x) zz.1 zz.2 - fullDensS0 (P0Clean x) zz.1 zz.2)) =
    (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ((∏ p ∈ oddPrimesLe (P0Clean x), localF2NonJac (P0Clean x) zz.1 zz.2 p) -
                 (∏ p ∈ oddPrimesLe (P0Clean x), localF0 (P0Clean x) zz.1 zz.2 p))) +
    (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ d ≤ ⌊(Real.log x) ^ 8500⌋₊),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) +
    (∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                ∑ d ∈ (qClean zz.1 zz.2).divisors.filter (fun d => 1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d),
                  (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) zz.1 zz.2 p) *
                    jacWeight d * (jacobiSym (zz.1.re * zz.2.re) d : ℝ)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun zz hz => ?_)
  unfold superGoodOffPos at hz
  obtain ⟨hzz, _, hsq, hre, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hbox, hcut, _⟩ := Finset.mem_filter.mp hzz
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hbox
  have hc : gCross zz.1 zz.2 ≠ 0 :=
    abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hcut)
  rw [fullDensS2_sub_fullDensS0_expand (mem_gBoxAll_iff.mp hz₁).1
    (mem_gBoxAll_iff.mp hz₂).1 hc hsq hre,
    splitDivisorsFI _ ⌊(Real.log x) ^ 8500⌋₊, mul_add, mul_add, add_assoc]

set_option maxHeartbeats 800000 in
private lemma splitOffDiagFI (x δ : ℝ) (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ) :
    (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                (bonfPairS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                 2 * bonfPairS1 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 +
                 bonfPairS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2)) =
    (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                ((bonfPairS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                  bonfMainS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2) -
                 2 * (bonfPairS1 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                  bonfMainS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2))) +
    (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                (bonfPairS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                 bonfMainS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2)) +
    (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                (bonfMainS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                 bonfMainS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun zz _ => ?_)
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The six established error estimates consume nine sixteenths of the budget. -/
theorem typeIIBoxBound_of_largeD (hLarge : LargeDDispersionBoundFI) : TypeIIBoxBoundFI := by
  intro δ hδ hδ'
  obtain ⟨Xpre, h16pre, runpre⟩ := bilinear_diff_clean_dispersion_reduction δ hδ hδ'
  obtain ⟨Xdiag, h16diag, rundiag⟩ := clean_dispersion_k_reduce_to_bonf_offdiag δ hδ hδ'
  obtain ⟨Xs01, h16s01, runs01⟩ := bonf_offdiag_S0_S1_main_error_bound δ hδ hδ'
  obtain ⟨Xs2, h16s2, runs2⟩ := bonf_offdiag_S2_main_error_bound δ hδ hδ'
  obtain ⟨Xexp, h16exp, runexp⟩ := bonf_main_diff_reduce_to_superGood δ hδ hδ'
  obtain ⟨Xd1, h16d1, rund1⟩ := bonf_main_diff_d1_bound δ hδ hδ'
  obtain ⟨Xsmall, h16small, runsmall⟩ := bonf_main_diff_small_d_bound δ hδ hδ'
  obtain ⟨Xlarge, h16large, runlarge⟩ := hLarge δ hδ hδ'
  refine ⟨(max (max (max Xpre Xdiag) (max Xs01 Xs2)) (max (max Xexp Xd1) (max Xsmall Xlarge))), h16pre.trans ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  intro x hx D₀ D₁ M₀ M₁ α β hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hα hβ
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxpre, hxdiag⟩, ⟨hxs01, hxs2⟩⟩, ⟨⟨hxexp, hxd1⟩, ⟨hxsmall, hxlarge⟩⟩⟩ := hx
  apply runpre x hxpre D₀ D₁ M₀ M₁ α β hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hα hβ
  intro k hk
  have hclean : ∀ d, |αClean (rBonf x) α d| ≤ 1 := by
    intro d
    unfold αClean
    split
    · exact hα.bound d
    · simp
  have hsupp : ∀ d : ℕ, αClean (rBonf x) α d ≠ 0 → d.primeFactors.card ≤ rBonf x := by
    intro d hd
    by_contra hn
    exact hd (ite_eq_right hn)
  have hdiag := rundiag x hxdiag D₀ D₁ M₀ M₁ k (αClean (rBonf x) α) hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hclean
  have hs01 := runs01 x hxs01 D₀ D₁ M₀ M₁ k (αClean (rBonf x) α) hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hclean hsupp
  have hs2 := runs2 x hxs2 D₀ D₁ M₀ M₁ k (αClean (rBonf x) α) hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hclean hsupp
  have hexp := runexp x hxexp D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα.bound
  have hd1 := rund1 x hxd1 D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  have hsmall := runsmall x hxsmall D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  have hlarge := runlarge x hxlarge D₀ D₁ M₀ M₁ k α hD₀ hD hD₂ hD₁ hM₀ hM hM₂ hDM hlo hk hα
  rw [splitOffDiagFI] at hdiag
  rw [splitDensitiesFI] at hexp
  have htri := abs_add_le
    _ _ |>.trans (add_le_add (abs_add_le _ _) (le_refl _)) |>.trans
      (add_le_add (add_le_add hd1 hsmall) hlarge)
  have hmain := (le_abs_self _).trans (hexp.trans (add_le_add (le_refl _) htri))
  have hs01' := (le_abs_self _).trans hs01
  have hs2' := (le_abs_self _).trans hs2
  refine hdiag.trans ((add_le_add (le_refl _) (add_le_add (add_le_add hs01' hs2') hmain)).trans ?_)
  exact le_of_eq (by ring)

theorem frozen_main_of_largeD (hLarge : LargeDDispersionBoundFI) : FrozenMainStatementFI :=
  frozen_main_of_typeII_box (typeIIBoxBound_of_largeD hLarge)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
