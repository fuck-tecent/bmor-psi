import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Statement from OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd
-- NavierStokes.FourierAlias.torusMean_intervalIntegral
-- Independently proved here for the frozen statement. Swap over compact rectangles.

open MeasureTheory Set


theorem Conjectures.Millennium.TorusRadialFubini : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], let P := ℝ × ℝ
    let mean := fun g : P → E => ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, g (x,y)
    let Z := ℝ × P
    let slice := fun (g : Z → E) (u : ℝ) => mean (fun Y => g (u,Y))
    ∀ g : Z → E, Continuous g → ∀ a b : ℝ, a ≤ b →
      mean (fun Y => ∫ r in a..b, g (r,Y)) = ∫ r in a..b, slice g r) := by
  intro E _ _ P mean Z slice g hg a b hab
  have swap (F : ℝ → ℝ → E) (hF : Continuous (Function.uncurry F)) :
      (∫ x in (0:ℝ)..1, ∫ r in a..b, F x r) =
        ∫ r in a..b, ∫ x in (0:ℝ)..1, F x r := by
    apply intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le hab, uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  let F := fun (y r : ℝ) => ∫ x in (0:ℝ)..1, g (r,(x,y))
  have inner (y : ℝ) : (∫ x in (0:ℝ)..1, ∫ r in a..b, g (r,(x,y))) =
      ∫ r in a..b, F y r := by
    apply swap (fun x r => g (r,(x,y)))
    exact hg.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
  have hc : Continuous (Function.uncurry F) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => fun x => g (p.2,(x,p.1)))
    exact hg.comp (continuous_fst.snd.prodMk (continuous_snd.prodMk continuous_fst.fst))
  change (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ r in a..b, g (r,(x,y))) = _
  simp_rw [inner]
  exact swap F hc
