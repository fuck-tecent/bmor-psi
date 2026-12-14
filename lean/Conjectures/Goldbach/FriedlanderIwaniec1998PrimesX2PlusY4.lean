import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.SpinAssemblyFI

open Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

theorem Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4 : (letI := Classical.propDecidable;
∃ c_fi : ℝ, 0 < c_fi ∧
  (∀ M : ℕ, 1 ≤ M →
    (4 / Real.pi) * ((1 / (M : ℝ)) *
      (∑ j ∈ Finset.Icc 1 M,
        Real.sqrt (1 - ((((j : ℝ) / (M : ℝ)) ^ 4))))) ≤ c_fi ∧
    c_fi ≤ (4 / Real.pi) * ((1 / (M : ℝ)) *
      (∑ j ∈ Finset.range M,
        Real.sqrt (1 - ((((j : ℝ) / (M : ℝ)) ^ 4)))))) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
            ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
              (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)),
              ArithmeticFunction.vonMangoldt (a ^ 2 + b ^ 4)) -
         c_fi * (x ^ ((3 : ℝ) / 4))| ≤
          ε * (x ^ ((3 : ℝ) / 4))) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ X₁ : ℝ, 4 ≤ X₁ ∧
      ∀ x : ℝ, X₁ ≤ x →
        |(∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
            (((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
                (fun b : ℕ =>
                  (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x) ∧ (a ^ 2 + b ^ 4).Prime)).card : ℝ)) -
         c_fi * (x ^ ((3 : ℝ) / 4)) / Real.log x| ≤
          ε * (x ^ ((3 : ℝ) / 4)) / Real.log x)) := by
  apply frozen_main_of_low_spin
  apply SpinTailLowReductionFI
  intro δ hδ hδ'
  obtain ⟨X, hX, hs⟩ := SpinSmallBudgetFI δ hδ hδ'
  obtain ⟨Y, _, hl⟩ := spinLargeModelBoundFI δ hδ hδ'
  obtain ⟨Z, hz⟩ := Filter.eventually_atTop.1 (SpinTailEventualSizeFI hδ)
  refine ⟨max X (max Y Z), hX.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
  obtain ⟨hxX, hYZ⟩ := max_le_iff.mp hx
  obtain ⟨hxY, hxZ⟩ := max_le_iff.mp hYZ
  obtain ⟨_, hlog, _⟩ := hz x hxZ
  have hx1 : 1 ≤ x := le_trans (by norm_num) (hX.trans hxX)
  have hx0 : 0 < x := by linarith
  have hd1 : 1 ≤ D := (Nat.le_floor (by rw [Nat.cast_one]
                                        exact Real.one_le_rpow hx1 (by positivity))).trans hd
  have hnx : (N : ℝ) ≤ x := (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_right N (hm₀.trans hm₁)).trans hm)).trans (Nat.floor_le hx0.le)
  have hs' := hs x hxX D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
  have hl' : |spinLargeModelSumFI x δ D N M₀ M₁ k (spinCutoffFI x) (spinLargeKFI x) α| ≤
      1 / 16 * midBudgetFI x N :=
    hl x hxY D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha.bound _ le_rfl
  have he := spinLargeApproxFI (δ := δ) (E := spinCutoffFI x) (k := k) (M₀ := M₀)
    hx0 hlog hd1 hdn hn hm hnx ha.bound
  have hnn : 0 ≤ midBudgetFI x N := by unfold midBudgetFI; positivity
  unfold SpinTailMixedFI
  refine (abs_add_le _ _).trans ?_
  linarith only [hs', hl', he, hnn, abs_sub_abs_le_abs_sub
    (∑ u ∈ Finset.Icc 1 (N / (largeDThreshold N + 1)) \ SpinTailSmallFI x,
      SpinTailOldSumFI x δ D N M₀ M₁ k (spinCutoffFI x) α u)
    (spinLargeModelSumFI x δ D N M₀ M₁ k (spinCutoffFI x) (spinLargeKFI x) α)]
