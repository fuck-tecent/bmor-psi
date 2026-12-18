import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Statement from OpenAI, NavierStokesAndEuler, revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd
-- NavierStokes.PeriodicIntegration.hasDerivAt_cubeIntegral_of_hasDerivAt
-- Independently proved here for the frozen statement. Use a compact neighborhood within the time domain.

open MeasureTheory Set Filter


theorem Conjectures.Millennium.CubeObservableTimeDerivative : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], let V := EuclideanSpace ℝ (Fin 3)
    let P := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    let Q := Set.Icc (0 : Fin 3 → ℝ) 1
    let A := fun h : V → E => ∫ y in Q, h (P y)
    ∀ J : Set ℝ, ∀ F : ℝ × V → E, ∀ G : ℝ × V → E, IsOpen J →
      ContinuousOn F (J ×ˢ Set.univ) → ContinuousOn G (J ×ˢ Set.univ) →
      (∀ t ∈ J, ∀ x, HasDerivAt (fun s => F (s,x)) (G (t,x)) t) →
      ∀ t ∈ J, HasDerivAt (fun s => A (fun x => F (s,x))) (A (fun x => G (t,x))) t) := by
  intro E _ _ V P Q A J F G hJ hF hG hd t ht
  obtain ⟨K, hKt, hKJ, hK⟩ := local_compact_nhds (hJ.mem_nhds ht)
  have hQ : IsCompact Q := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  obtain ⟨C, hC⟩ := (hK.prod (hQ.image P.continuous)).exists_bound_of_continuousOn
    (hG.mono (fun z hz => ⟨hKJ hz.1, mem_univ _⟩))
  have hf : ∀ s ∈ J, Continuous (fun y => F (s, P y)) := fun s hs =>
    hF.comp_continuous (continuous_const.prodMk P.continuous) (fun _ => ⟨hs, mem_univ _⟩)
  have hg : Continuous (fun y => G (t, P y)) :=
    hG.comp_continuous (continuous_const.prodMk P.continuous) (fun _ => ⟨ht, mem_univ _⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict Q) (F := fun s y => F (s, P y)) (F' := fun s y => G (s, P y))
    (bound := fun _ => C) hKt ?_ ((hf t ht).continuousOn.integrableOn_compact hQ)
    hg.aestronglyMeasurable ?_ (integrable_const C) ?_).2
  · exact eventually_of_mem (hJ.mem_nhds ht) fun s hs => (hf s hs).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem hQ.measurableSet
      fun y hy s hs => hC (s, P y) ⟨hs, mem_image_of_mem _ hy⟩
  · exact Eventually.of_forall fun y s hs => hd s (hKJ hs) (P y)
