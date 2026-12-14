import Conjectures.Tfc.Tf032.Minimizer
import Conjectures.Tfc.Tf032.Comparison

-- The height comparison TF32Cmp.unique applies for arbitrary dimension.
-- The variational existence proof works throughout the strict admissible range p > 2.
set_option maxHeartbeats 1500000 in
theorem Conjectures.Tfc.Tf032 : (by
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
    ∀ (N : ℕ) (α : ℝ), 3 ≤ N → 0 < α → α < 2 → ∃ d : ℝ, 0 < d ∧ ∀ p : ℝ, 2 < p → p < 2+d → target N α p 4) := by
  classical
  intro target N α hN ha haN
  have hN' : 1 ≤ N := by omega
  have haN' : α < (N:ℝ) := haN.trans_le (by exact_mod_cast (show 2 ≤ N by omega))
  obtain ⟨d,hd,h⟩ := TF32.near_two hN' ha
  refine ⟨d,hd,?_⟩
  intro p hp hp'
  exact TF32.sector TF32Cmp.unique N α p 4 hN' ha haN' hp (h p hp hp')
