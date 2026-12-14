import Conjectures.Tfc.Tf035.Existence



open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf035Proof.Height036.Strict Tf035Proof
open scoped ENNReal

theorem Conjectures.Tfc.Tf035 : (by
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
    ∀ (N : ℕ) (α : ℝ), 2 ≤ N → 1 < α → α < min 2 (N : ℝ) → ∃ d Q : ℝ, 0 < d ∧ d < 1 - α/(N : ℝ) ∧ 4 < Q ∧ ∀ p q : ℝ, 2 - d < p → p < 2 → Q < q → target N α p q) := by
  have hex : ∀ {a : Parameters}, a.IsAdmissible → ∃ u : Profile a.N, IsGroundState a u := @Tf035Proof.Direct057.ground_exists
  intro target N α hN hα hα'
  have hα₀ := zero_lt_one.trans hα
  obtain ⟨hα₂,hαN⟩ := lt_min_iff.mp hα'
  obtain ⟨d,Q,hd,hd',hQ,h⟩ := single_of_atom N α hN hα₀ hα₂ (Height035.atom_mid hN hα₀ hα₂)
  refine ⟨d,Q,hd,hd',hQ,?_⟩
  intro p q hp hp' hq
  exact global_step hex (regime hN hα₀ hαN hd' hQ hp hp' hq) (h p q hp hp' hq)
