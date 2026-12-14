import Conjectures.Tfc.Tf153.Critical
import Conjectures.Tfc.Tf153.Sharp
import Conjectures.Tfc.Tf153.Strict
import Conjectures.Tfc.Tf153.Uniform
import Conjectures.Tfc.Tf153.Bubble
import Conjectures.Tfc.Tf153.Distance

/-!
# Uniform HLS deficit for the fixed three-dimensional ground-state problem

The auxiliary critical sequence identifies the sharp constant. Spatial
normalization gives compactness of the intermediate moment, and local
variations exclude equality for positive minimizers. The last step compares
the interaction with that of every translated and rescaled extremal.
-/

open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology
namespace Gap153

theorem main : Result := by
  obtain ⟨hc,hm⟩ := criticalModel existence
  exact distance (bubble_opt hm) (uniform (strict (sharp hc)))

end Gap153

theorem Conjectures.Tfc.Tf153 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      let normρ := fun (f : X → ℝ) => (∫ x : X, |f x|^((3:ℝ)/2))^((2:ℝ)/3);
      let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
      let C := ((2:ℝ)*Real.pi^2)^(-(1:ℝ)/3);
      ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ u : X → ℝ, ground u → centered u →
        let ρ := fun x => |u x|^p;
        D u ≤ (1-δ)*C*(normρ ρ)^2 ∧
        ∀ (a : X) (b c : ℝ), 0 < b → 0 < c →
        η*normρ ρ ≤ normρ (fun x => ρ x - c*(2*b/(b^2+‖x-a‖^2))^2);
    target 3 1 (3/2) 4) := by
  obtain ⟨δ,η,hd,he,h⟩ := Gap153.main
  refine ⟨δ,η,hd,he,?_⟩
  intro u hu hcen
  exact h u (HardCap.from_frozen (N:=3) (α:=1) (p:=3/2) (q:=4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu) hcen
