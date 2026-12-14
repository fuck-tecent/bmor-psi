import Conjectures.Tfc.Tf052.Finish

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

theorem Conjectures.Tfc.Tf052 : (by
    classical
    exact
    ∀ (N : ℕ) (m : ℝ), 2 ≤ N → 1 < m → m < 2 → let X := EuclideanSpace ℝ (Fin N);
    let M := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      (∫ x : X, |f x|^m)=1 ∧ (∫ x : X, |f x|^2)=1;
    let U := fun (f : X → ℝ) (ξ : X) =>
      let g := fun x : X => ((f x : ℝ) : ℂ);
      if h : MeasureTheory.MemLp g 2 MeasureTheory.volume then
        ((2*Real.pi)^(-(N : ℝ)/2) : ℝ) •
          ((MeasureTheory.Lp.fourierTransformₗᵢ X ℂ (h.toLp g)) ((2*Real.pi)⁻¹ • ξ)) else 0;
    let proper := fun (t : ℝ) (f : X → ℝ) =>
      MeasureTheory.Integrable (fun ξ => Real.log ‖ξ‖ * ‖U f ξ‖^2) MeasureTheory.volume ∧
      (t≠0 → MeasureTheory.Integrable (fun x => (f x)^2*Real.log (f x)) MeasureTheory.volume);
    let K := fun (t : ℝ) (f : X → ℝ) => (∫ ξ : X, -Real.log ‖ξ‖ * ‖U f ξ‖^2)
      - t*(∫ x : X, (f x)^2*Real.log (f x));
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let global := fun (t : ℝ) (f : X → ℝ) => M f ∧ centered f ∧ proper t f ∧
      (∀ g, M g → proper t g → K t g ≤ K t f);
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → t < b → ∃ f, global t f ∧ (∀ g, global t g → g =ᵐ[MeasureTheory.volume] f)) := by
  exact TF52.bridge TF52.unique
