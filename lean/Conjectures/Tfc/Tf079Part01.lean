import Conjectures.Tfc.Tf079Part01.Galerkin

theorem Conjectures.Tfc.Tf079Part01 : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    2 < p → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p-2 →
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
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    (∃ F : Finset (X → ℝ), (∀ u ∈ F, ground u ∧ dec 0 u) ∧
      ∀ u : X → ℝ, ground u → dec 0 u → ∃ v ∈ F, u =ᵐ[MeasureTheory.volume] v) ∧
    (∀ u : X → ℝ, ground u → dec 0 u →
      ∃ R : ℝ, 0 < R ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 < u x ↔ ‖x‖ < R) ∧
      let μ := (MeasureTheory.volume : MeasureTheory.Measure X).restrict (Metric.ball 0 R);
      let Y := MeasureTheory.Lp ℝ 2 μ;
      let m := 2/p; let n := q/p; let ρ := fun x => (u x)^p;
      let ell := fun x => (m-1)*(ρ x)^(m-2)+(n-1)*(ρ x)^(n-2);
      ∃ H : Submodule ℝ Y, (∀ f : Y, f ∈ H ↔ ∃ g : ℝ → ℝ, ∀ᵐ x ∂μ, f x = g ‖x‖) ∧
       ∃ L : H ≃L[ℝ] H,
         (∀ f : H, ∀ᵐ x ∂μ, ((L f).val : Y) x = ell x * (f.val : Y) x -
           ∫ y, K (x-y)*(f.val : Y) y ∂μ) ∧
         (∃ f : H, inner ℝ f (L f) < 0) ∧
         (∀ M : Submodule ℝ H, (∀ f ∈ M, f ≠ 0 → inner ℝ f (L f) < 0) →
           Module.rank ℝ M ≤ 1))) :=
  Spectral079.weak_reduction (Spectral079.Gal.weak_of_expand TF079Angular.angular_expansion)
