import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Statement from OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd
-- NavierStokes.PeriodicIntegration.cubeIntegral_continuousOn
-- Independently proved here for the frozen statement. Bound all time slices on one compact product.

open MeasureTheory Set


theorem Conjectures.Millennium.CubeContinuousTimeFamily : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], let V := EuclideanSpace ℝ (Fin 3)
    let P := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    let Q := Set.Icc (0 : Fin 3 → ℝ) 1
    let A := fun h : V → E => ∫ y in Q, h (P y)
    ∀ J : Set ℝ, ∀ F : ℝ × V → E, IsCompact J → ContinuousOn F (J ×ˢ Set.univ) →
      ContinuousOn (fun t => A (fun x => F (t,x))) J) := by
  intro E _ _ V P Q A J F hJ hF
  have hQ : IsCompact Q := isCompact_Icc
  haveI : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  have hK := hJ.prod (hQ.image P.continuous)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF.mono (fun z hz => ⟨hz.1, mem_univ _⟩))
  refine continuousOn_of_dominated (μ := volume.restrict Q)
    (F := fun t y => F (t, P y)) (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro t ht
    have h : Continuous (fun y => F (t, P y)) :=
      hF.comp_continuous (continuous_const.prodMk P.continuous) (fun _ => ⟨ht, mem_univ _⟩)
    exact h.aestronglyMeasurable
  · intro t ht
    exact ae_restrict_of_forall_mem hQ.measurableSet
      (fun y hy => hC (t, P y) ⟨ht, mem_image_of_mem _ hy⟩)
  · refine Filter.Eventually.of_forall fun y => ?_
    exact hF.comp (continuous_id.prodMk (continuous_const (y := P y))).continuousOn
      (fun _ ht => ⟨ht, mem_univ _⟩)
