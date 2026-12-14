import Mathlib
import Conjectures.Tfc.Tf012

-- N12.main in our verified TF012 proves uniqueness through q = 2p.
-- The upper endpoint here is below 2p since admissibility gives 1 < p.
open TfcTf000

theorem Conjectures.Tfc.Tf013 : (by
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
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 1 + α/(N : ℝ) < p → p < 2 → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → q ≤ (4*p+2)/3 → target N α p q) := by
  intro target N a p q hN ha hb hp hp' hq hq' u v hu hv
  have hn : 0 < (N : ℝ) := by positivity
  have h : Parameters.IsAdmissible ⟨N, a, p, q⟩ := by
    refine ⟨hN, ha, hb.trans_le (min_le_right ..), ?_, hq⟩
    change ((N : ℝ) + a) / N < p
    rw [add_div, div_self hn.ne']
    exact hp
  have h1 : 1 < p := h.p_gt_one
  have h2 : q ≤ 2 * p := by linarith only [h1, hq']
  exact N12.main h hb hp' h2 (Slide015.raw_to_ground h hu) (Slide015.raw_to_ground h hv)
