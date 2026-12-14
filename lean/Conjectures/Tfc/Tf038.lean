import Mathlib
import Conjectures.Tfc.Tf037

-- Uses the interval lemma of ZhiliZeng6648 at public commit 2cb90c4b3f10db03b8c3a2040f82e9f973fe7960.

theorem Conjectures.Tfc.Tf038 : (by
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
    ∀ N : ℕ, 2 ≤ N → (∀ α Q : ℝ, 0 < α → α < 1 → 4 < Q → Q < 2+2/(1-α) → ∃ d : ℝ, 0 < d ∧ d < 1 - α/(N : ℝ) ∧ ∀ p q : ℝ, 2 - d < p → p < 2 → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → q ≤ Q → target N α p q) ∧ (∃ d : ℝ, 0 < d ∧ d < 1-1/(N : ℝ) ∧ ∀ p q : ℝ, 2 - d < p → p < 2 → 2*(N : ℝ)*p/((N : ℝ)+1) < q → target N 1 p q)) := by
  intro target N hN
  have hN' : 1 ≤ N := by omega
  have hNReal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro α Q hα hα1 _ _
    have ha : α < min 2 (N : ℝ) := lt_min (by linarith) (by linarith)
    obtain ⟨d, hd, hdlt, bound⟩ := N37Spec.interval hN' hα ha
    refine ⟨d, hd, hdlt, ?_⟩
    intro p q hp hp2 hq _
    exact bound p q hp hp2 hq
  · have ha : (1 : ℝ) < min 2 (N : ℝ) := lt_min (by norm_num) (by linarith)
    exact N37Spec.interval hN' (by norm_num) ha
