import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindZetaSevenEighths
import Conjectures.EmberEdisonNumberTheory.AxiommathZetaFactorNonvanishing.ContinuationUniqueness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath. Reuses the archived continuation and handles its residue at 1.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/Nonvanishing/Descent/HolomorphicFactors.lean
-/

namespace Goldbach.Dedekind

open Filter
open scoped Topology

theorem nonzero_of_dedekind_product
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hfactor : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta L s =
      (∏ i, f i s) * NumberField.dedekindZeta K s) :
    ∀ i s, 7 / 8 < s.re → f i s ≠ 0 := by
  classical
  have hprod : Differentiable ℂ (fun s => ∏ i, f i s) :=
    Differentiable.fun_finsetProd (fun i _ => hf i)
  obtain ⟨zK, hzK, hK, _⟩ := Conjectures.EmberEdisonNumberTheory.AxiommathDedekindZetaSevenEighths K
  obtain ⟨zL, hzL, hL, hnzL⟩ := Conjectures.EmberEdisonNumberTheory.AxiommathDedekindZetaSevenEighths L
  have hident : Set.EqOn (fun s => (∏ i, f i s) * zK s) zL ({1}ᶜ : Set ℂ) :=
    DedekindZetaZeroFree.continuation_unique_off_one _ _
      (hprod.differentiableOn.mul hzK) hzL (fun s hs => by rw [hL s hs, hK s hs, hfactor s hs])
  intro i s hs
  by_cases h1 : s = 1
  · subst s
    have hp : Tendsto (fun x : ℝ => ∏ j, f j (x : ℂ)) (𝓝[>] 1)
        (𝓝 (∏ j, f j 1)) := by
      apply tendsto_finsetProd
      intro j _
      exact (hf j).continuous.continuousAt.tendsto.comp
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hlim := hp.mul (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    have hres : (NumberField.dedekindZeta_residue L : ℂ) =
        (∏ j, f j 1) * (NumberField.dedekindZeta_residue K : ℂ) := by
      apply tendsto_nhds_unique (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT L)
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 1 < (x : ℂ).re := hx
      rw [hfactor (x : ℂ) hx']
      ring
    have hne : (NumberField.dedekindZeta_residue L : ℂ) ≠ 0 := by
      exact_mod_cast NumberField.dedekindZeta_residue_ne_zero L
    rw [hres] at hne
    exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1) i (Finset.mem_univ i)
  · have hne : (∏ j, f j s) * zK s ≠ 0 := by
      have heq : (∏ j, f j s) * zK s = zL s :=
        hident (show s ∈ ({1}ᶜ : Set ℂ) from h1)
      rw [heq]
      exact hnzL s hs h1
    exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1) i (Finset.mem_univ i)

end Goldbach.Dedekind
