import Mathlib

open Set MeasureTheory

theorem Conjectures.Millennium.CubeZeroEnergyFaces : (by
  classical
  exact
    let V := EuclideanSpace ℝ (Fin 3)
    let P := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    let Q := Set.Icc (0 : Fin 3 → ℝ) 1
    ∀ g : V → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∫ y in Q, g (P y)) = 0 → ∀ y ∈ Q, g (P y) = 0) := by
  intro V P Q g hg hn hz y hy
  have hc : Continuous (fun x => g (P x)) := hg.comp P.continuous
  have hi : IntegrableOn (fun x => g (P x)) Q := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hzero : (fun x => g (P x)) =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => hn (P x)) hi).mp hz
  have hint : (interior Q).Nonempty := by
    refine ⟨fun _ => (1/2 : ℝ), mem_interior_iff_mem_nhds.mpr ?_⟩
    apply pi_Icc_mem_nhds
    · intro i
      change (0 : ℝ) < 1/2
      norm_num
    · intro i
      change (1 : ℝ)/2 < 1
      norm_num
  have hQ : Convex ℝ Q := convex_Icc _ _
  have hd : Q ⊆ closure (interior Q) := by
    rw [hQ.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  exact Measure.eqOn_of_ae_eq hzero hc.continuousOn continuous_zero.continuousOn hd hy
