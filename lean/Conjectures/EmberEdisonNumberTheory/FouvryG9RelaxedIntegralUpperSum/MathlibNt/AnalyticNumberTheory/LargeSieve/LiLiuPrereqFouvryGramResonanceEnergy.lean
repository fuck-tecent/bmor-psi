import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceEnergy (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem beta_positive
    {N : Finset ℕ} {x εSupport T : ℝ} (hx : 1 < x)
    (hSupport : x ^ εSupport ≤ T) (hNT : ∀ n ∈ N, T ≤ (n : ℝ)) :
    ∀ n ∈ N, 0 < n := by
  intro n hn
  have hp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) εSupport
  have hnreal := hp.trans_le (hSupport.trans (hNT n hn))
  exact_mod_cast hnreal

theorem wSeparatedCorrelationEnergy_resonance_local
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ Czero Cnonzero : ℝ, 0 < Czero ∧ 0 < Cnonzero ∧
    ∀ (N : Finset ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ) (K : WExtractedKey)
      (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → 1 < x → η < εSupport → x ^ εSupport ≤ T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
          (∑ v ∈ wGramResonanceBases (wGramZeroLabels K a (wCoprimeFiber x N S
              (wGramPrefix N a x η R S M Z K b j cap positive) c)),
            wGramResonanceScale K ε v) +
        ∑ L ∈ (wGramLabels (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)).filter
              (fun L => wGramNumerator K a L ≠ 0),
          |wGramWeight K β ζ L| *
            wGramFouvryCost κ Cnonzero a R S M Z K j cap L := by
  obtain ⟨Czero, hCzero, hzero⟩ := wGramZeroLabels_sum_le_local_scales hε
  obtain ⟨Cnonzero, hCnonzero, henergy⟩ := wSeparatedCorrelationEnergy_fouvry hκ
  refine ⟨Czero, Cnonzero, hCzero, hCnonzero, ?_⟩
  intro N a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hx hη hSupport hBβ hBζ hβ hζ
  have hN := beta_positive hx hSupport hNT
  have hT := iv3_resonance_support_gap hx hη hSupport
  have hz := hzero N a x η R S M Z T K b j cap positive c
    (wCoprimeFiber x N S (wGramPrefix N a x η R S M Z K b j cap positive) c)
    β ζ Bβ Bζ hN ha hR hS hM hZ hNT hT
    (wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c)
    hBβ hBζ hβ hζ
  exact (henergy N a x η R S M Z K b j cap positive c β ζ hN ha hR hS hM hZ).trans
    (add_le_add hz le_rfl)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
