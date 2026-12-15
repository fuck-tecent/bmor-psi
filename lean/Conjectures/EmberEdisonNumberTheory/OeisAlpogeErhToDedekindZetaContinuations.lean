import Mathlib

/-
SPDX-License-Identifier: MIT
MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/lean/erh_bridge/ERHBridge.lean
-/

open Filter Topology in
theorem Conjectures.EmberEdisonNumberTheory.OeisAlpogeErhToDedekindZetaContinuations : ((∀ (F : Type) [Field F] [NumberField F],
      ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
        (∀ s : ℂ, 1 < s.re → W s = (s - 1) * NumberField.dedekindZeta F s) ∧
        (∀ s : ℂ, 0 < s.re → W s = 0 → s.re = 1 / 2)) →
    ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
      DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) →
      (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) := by
  intro h K _ _ Z hZdiff hZeq s hs0 hs1 hZs
  obtain ⟨W, hWdiff, hWeq, hWzero⟩ := h K
  have hUopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hUconn : IsPreconnected ({1}ᶜ : Set ℂ) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ (1 : ℂ)).isPreconnected
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hV : AnalyticOnNhd ℂ (fun t : ℂ => (t - 1) * Z t) ({1}ᶜ : Set ℂ) :=
    ((differentiable_id.sub_const (1 : ℂ)).differentiableOn.mul hZdiff).analyticOnNhd hUopen
  have hW : AnalyticOnNhd ℂ W ({1}ᶜ : Set ℂ) := hWdiff.differentiableOn.analyticOnNhd hUopen
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hev : (fun t : ℂ => (t - 1) * Z t) =ᶠ[𝓝 (2 : ℂ)] W := by
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with t ht
    rw [hWeq t ht, hZeq t ht]
  have heq := hV.eqOn_of_preconnected_of_eventuallyEq hW hUconn h2 hev
  have hsU : s ∈ ({1}ᶜ : Set ℂ) := by
    intro hs
    rw [Set.mem_singleton_iff] at hs
    rw [hs, Complex.one_re] at hs1
    exact lt_irrefl _ hs1
  have hWs : W s = 0 := by
    have := heq hsU
    simp only [hZs, mul_zero] at this
    exact this.symm
  exact hWzero s hs0 hWs
