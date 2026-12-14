import Conjectures.Tfc.Tf074.PairLimit
import Conjectures.Tfc.Tf074.Tf072Payment

/- TF074. Uniform high-q uniqueness near the physical anchor.
The two limits agree by the TF072 row certificate. A varying-power
secant argument rules out a pair of distinct approximating profiles.
This proof uses the TF075 package by tbbnozomi at revision
884101853b057dca7e8bc5fad8cdc1dce5cba2fe, with the local TF072 work
of kamyururi and the earlier groundwork credited in its source files.
The pair argument does not need a numerical threshold from TF073. -/

theorem Conjectures.Tfc.Tf074 : (by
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
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∃ d Q : ℝ, 0 < d ∧ ∀ α p q : ℝ, |α-1| < d → |p-3/2| < d → 0 < α → α < 3 → 1+α/3 < p → 6*p/(3+α) < q → Q ≤ q → target 3 α p q) := by
  have hc := TF075Prior.Scout072.raw_iff_row_jacobi_finite.mp
    TF075Prior.Scout072.Cert.solved_072
  exact Pair74.uniform_uniqueness hc.1 hc.2.1
