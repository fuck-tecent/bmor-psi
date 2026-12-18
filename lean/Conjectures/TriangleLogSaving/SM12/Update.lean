import Conjectures.TriangleLogSaving.SM12.Defs

noncomputable section
namespace Mesh12
open Set Function MeasureTheory Filter

abbrev unitSeg := Icc (0:ℝ) 1
abbrev unitMeasure := (volume : Measure ℝ).restrict unitSeg
abbrev cubeMeasure (ι : Type) [Fintype ι] := (volume : Measure (ι → ℝ)).restrict (cube ι)

lemma cube_measure_eq {ι : Type} [Fintype ι] :
    cubeMeasure ι = Measure.pi (fun _ : ι => unitMeasure) := by
  have he : cube ι = Set.univ.pi (fun _ : ι => unitSeg) := by
    ext x
    rw [mem_univ_pi]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  unfold cubeMeasure
  rw [he,volume_pi,Measure.restrict_pi_pi]

theorem cube_update_preserving {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ => update z.1 p z.2)
      ((cubeMeasure ι).prod unitMeasure) (cubeMeasure ι) := by
  rw [cube_measure_eq]
  refine ⟨measurable_update', ?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hS)]
  have he :
      (fun z : (ι → ℝ) × ℝ => update z.1 p z.2) ⁻¹' (Set.univ.pi S) =
      (Set.univ.pi (update S p Set.univ)) ×ˢ S p := by
    ext ⟨x,u⟩
    simp only [mem_preimage,mem_prod,mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa only [update_self] using h p⟩
      by_cases hi : i = p
      · subst i; simp
      · simpa only [update_of_ne hi] using h i
    · rintro ⟨h,hu⟩ i
      by_cases hi : i = p
      · subst i; simpa only [update_self]
      · simpa only [update_of_ne hi] using h i
  rw [he,Measure.prod_prod,Measure.pi_pi]
  have hprod : (fun i => unitMeasure (update S p univ i)) =
      update (fun i => unitMeasure (S i)) p 1 := by
    funext i
    by_cases hi : i = p
    · subst i
      simp [unitMeasure,unitSeg,Real.volume_Icc]
    · simp only [update_of_ne hi]
  rw [hprod, Finset.prod_update_of_mem (Finset.mem_univ p),one_mul]
  rw [←Finset.prod_erase_mul Finset.univ (fun i => unitMeasure (S i)) (Finset.mem_univ p)]
  simp only [Finset.sdiff_singleton_eq_erase]

theorem cube_integral_slices {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℝ) → E) (hf : Integrable f (cubeMeasure ι)) (p : ι) :
    (∫ x in cube ι, f x) = ∫ x in cube ι, ∫ u in unitSeg, f (update x p u) := by
  let P := cube_update_preserving p
  have h := P.integrable_comp_of_integrable hf
  have hh := integral_map P.measurable.aemeasurable (f := f)
    (by rw [P.map_eq]; exact hf.aestronglyMeasurable)
  rw [P.map_eq] at hh
  exact hh.trans (integral_prod _ h)

theorem cube_update_integral {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℂ) (hf : Continuous f) (p : ι) :
    (∫ x in cube ι, f x) = ∫ x in cube ι, ∫ u in Set.Icc (0:ℝ) 1, f (update x p u) :=
  cube_integral_slices f (hf.continuousOn.integrableOn_compact isCompact_Icc) p

end Mesh12
