import Mathlib
import Conjectures.Tfc.Tf076

/- Specialize the local isolation conclusion of TF-076 by quietsmile
   (Goldbach Proofs, commit fc87b2715). The two covering hypotheses are
   unnecessary once the full isolation theorem is available. -/
theorem Conjectures.Tfc.Q4LocalIsolation : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3)
    let K : X → ℝ := fun x =>
      if x = 0 then 0 else (2 * Real.pi^2 * ‖x‖^2)⁻¹
    let rho : (X → ℝ) → X → ℝ := fun u x => |u x|^((3 : ℝ)/2)
    let I : (X → ℝ) → X → ℝ := fun f x => ∫ y : X, K (x-y) * f y
    let D : (X → ℝ) → (X → ℝ) → ℝ := fun f g =>
      ∫ x : X, (I g x) * f x
    let C : ℝ → (X → ℝ) → ℝ := fun q u =>
      (∫ x : X, |u x|^2)/2 + (∫ x : X, |u x|^q)/q
    let E : ℝ → (X → ℝ) → ℝ := fun q u => C q u - D (rho u) (rho u)/3
    let P : ℝ → (X → ℝ) → ℝ := fun q u => 3*C q u - 4*D (rho u) (rho u)/3
    let admissible : ℝ → (X → ℝ) → Prop := fun q u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] fun _ => 0) ∧ P q u = 0
    let stationary : ℝ → (X → ℝ) → Prop := fun q u =>
      admissible q u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = I (rho u) x * (u x)^((1 : ℝ)/2))
    let centered : (X → ℝ) → Prop := fun u =>
      ∃ w : NNReal → ℝ, Antitone w ∧ u =ᵐ[MeasureTheory.volume] fun x => w ‖x‖₊
    let ground : ℝ → (X → ℝ) → Prop := fun q u =>
      stationary q u ∧ centered u ∧ ∀ w, admissible q w → E q u ≤ E q w
    let G : Set (NNReal → ℝ) := {V | Continuous V ∧
      (∃ L : ℝ, Filter.Tendsto (fun r : NNReal => (1+(r : ℝ)^2)*V r) Filter.atTop (nhds L)) ∧
      (∃ C₀ : ℝ, ∀ r : NNReal, |(1+(r : ℝ)^2)*V r| ≤ C₀) ∧
      (∃ u, ground 4 u ∧ ∀ᵐ x ∂MeasureTheory.volume, I (rho u) x = V ‖x‖₊)}
    (∀ u, ground 4 u → ∃ V ∈ G, ∀ᵐ x ∂MeasureTheory.volume, I (rho u) x = V ‖x‖₊) →
    (∀ d : (NNReal → ℝ) → ℝ, (∀ V ∈ G, 0 < d V) →
        ∃ S : Set (NNReal → ℝ), S.Finite ∧ S ⊆ G ∧
          ∀ W ∈ G, ∃ V ∈ S, ∀ r : NNReal, |(1+(r : ℝ)^2)*(W r - V r)| < d V) →
    (∀ V ∈ G, ∃ δ > 0, ∀ W ∈ G,
      (∀ r : NNReal, |(1+(r : ℝ)^2)*(W r - V r)| < δ) → W = V)) := by
  exact fun _ _ => Conjectures.Tfc.Tf076.2.2.1
