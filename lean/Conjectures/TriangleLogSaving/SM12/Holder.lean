import Conjectures.TriangleLogSaving.SM12.Inverse

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Mesh12

private lemma holder_sqrt_mem {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hn : ∀ t, 0 ≤ f t) :
    MemLp (fun t => Real.sqrt (f t)) 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aemeasurable.sqrt.aestronglyMeasurable]
  simpa only [Real.sq_sqrt (hn _)] using hf

private lemma holder_pair {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    Integrable (fun t => Real.sqrt (f t) * Real.sqrt (g t)) μ ∧
    (∫ t, Real.sqrt (f t) * Real.sqrt (g t) ∂μ) ≤
      Real.sqrt (∫ t, f t ∂μ) * Real.sqrt (∫ t, g t ∂μ) := by
  have h1 := holder_sqrt_mem hf hf0
  have h2 := holder_sqrt_mem hg hg0
  refine ⟨h1.integrable_mul h2, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun t => Real.sqrt (f t)) (g := fun t => Real.sqrt (g t))
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using h1) (by simpa using h2)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two, Real.sq_sqrt (hf0 _), Real.sq_sqrt (hg0 _)] using h

theorem holder {ι : Type} [Fintype ι] (D : Set ℂ) (Y : (ι → ℝ) → ℂ → ℂ)
    (hD : IsCompact D) (hreg : Regular D Y) (hsmall : Small D Y)
    {δ C : ℝ} (hd : 0 < δ) (h1 : δ < 1) (hC : 0 < C)
    (hlocal : ∀ x ∈ cube ι, IntegrableOn (fun z => ‖Y x z‖^(-δ)) D ∧
      (∫ z in D, ‖Y x z‖^(-δ)) ≤ C) :
    ∃ M : (ι → ℝ) → ℝ, MemLp M 2 (volume.restrict (cube ι)) ∧
      ∃ S : Set (ι → ℝ), MeasurableSet S ∧ (∀ᵐ x ∂volume.restrict (cube ι), x ∈ S) ∧
        ∀ x ∈ cube ι, x ∈ S → IntegrableOn (fun z => ‖Y x z‖⁻¹) D ∧
          (∫ z in D, ‖Y x z‖⁻¹) ≤ M x := by
  let μ := volume.restrict (cube ι)
  let ν := volume.restrict D
  let F : (ι → ℝ) → ℂ → ℝ := fun x z => ‖Y x z‖ ^ (δ-2)
  let G : (ι → ℝ) → ℂ → ℝ := fun x z => ‖Y x z‖ ^ (-δ)
  have hf0 (x z) : 0 ≤ F x z := Real.rpow_nonneg (norm_nonneg _) _
  have hg0 (x z) : 0 ≤ G x z := Real.rpow_nonneg (norm_nonneg _) _
  have hF := inverse D Y hD hreg hsmall hd h1
  have ha : ∀ᵐ x ∂μ, Integrable (F x) ν := hF.prod_right_ae
  have hI : Integrable (fun x => ∫ z, F x z ∂ν) μ := hF.integral_prod_left
  let B := {x | ¬ Integrable (F x) ν}
  have hB : μ B = 0 := ae_iff.mp ha
  refine ⟨_, (holder_sqrt_mem hI (fun x => integral_nonneg (hf0 x))).const_mul (Real.sqrt C),
    (toMeasurable μ B)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · apply ae_iff.mpr
    change μ {x | ¬ x ∈ (toMeasurable μ B)ᶜ} = 0
    simpa using (measure_toMeasurable (μ := μ) B).trans hB
  · intro x hx hgood
    have hf : Integrable (F x) ν := by
      by_contra h
      exact hgood (subset_toMeasurable μ B h)
    obtain ⟨hg, hbound⟩ := hlocal x hx
    have hpair := holder_pair (f := G x) (g := F x) hg hf (hg0 x) (hf0 x)
    have he : (fun z => ‖Y x z‖⁻¹) =
        (fun z => Real.sqrt (G x z) * Real.sqrt (F x z)) := by
      funext z
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      unfold F G
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_add' (norm_nonneg _) (by linarith :
          -δ * (1/2) + (δ-2) * (1/2) ≠ 0),
        show -δ * (1/2) + (δ-2) * (1/2) = -1 by ring, Real.rpow_neg_one]
    change Integrable (fun z => ‖Y x z‖⁻¹) ν ∧
      (∫ z, (fun z => ‖Y x z‖⁻¹) z ∂ν) ≤ Real.sqrt C * Real.sqrt (∫ z, F x z ∂ν)
    rw [he]
    exact ⟨hpair.1, hpair.2.trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_left (Real.sqrt_nonneg C)).mpr (hbound.trans (Real.sq_sqrt hC.le).symm.le)) (Real.sqrt_nonneg _))⟩

end Mesh12
