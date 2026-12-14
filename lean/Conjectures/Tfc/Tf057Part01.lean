import Conjectures.Tfc.Tf057Part01.Minimizer
import Conjectures.Tfc.Tf057Part01.Comparison

-- The height comparison TF57Cmp.unique applies for arbitrary dimension.
-- The variational existence proof works throughout the strict admissible range p > 2.
set_option maxHeartbeats 1500000 in
theorem Conjectures.Tfc.Tf057Part01 : (by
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
      (∃ u : X → ℝ, ground u) ∧ (∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a));
    ∀ (N : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α < (N : ℝ) → ∃ e : ℝ, 0 < e ∧ e < min (1/4) (α/((N : ℝ)+α)) ∧ ∀ p q : ℝ, 0 < 2/p → 2/p < e → |q/p-2| < e → target N α p q) := by
  classical
  intro target N α hN ha haN
  obtain ⟨e,he,he',h⟩ := TF57.small_ratio hN ha
  refine ⟨e,he,he',?_⟩
  intro p q hp hp' hq
  obtain ⟨hp2, hm⟩ := h p q hp hp' hq
  exact TF57.sector TF57Cmp.unique N α p q hN ha haN hp2 hm
