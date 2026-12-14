import Conjectures.Tfc.Tf047.Finish

theorem Conjectures.Tfc.Tf047 : (by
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
      ground;
    ∀ N : ℕ, 2 ≤ N → let X := EuclideanSpace ℝ (Fin N);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let ω := (MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal;
    let R₀ := ω^(-1/(N : ℝ));
    let pin := fun t : ℝ => if t ≤ Real.log (4/3) then ((1+Real.sqrt (4*Real.exp (-t)-3))/2)^2 else 1/4;
    let pout := fun t : ℝ => if t ≤ Real.log (4/3) then ((1-Real.sqrt (4*Real.exp (-t)-3))/2)^2 else 1/4;
    ∀ (α : ℕ → ℝ) (u : ℕ → X → ℝ), tend α 0 →
      (∀ j, 0 < α j ∧ α j < min 2 ((N : ℝ)/3) ∧ target N (α j) (4/3) 4 (u j)) →
    ∃ (z : ℕ → X) (f : ℕ → ℝ → ℝ) (R : ℕ → ℝ),
    (∀ j, AntitoneOn (f j) (Set.Ici 0) ∧ ContinuousOn (f j) (Set.Ici 0) ∧
      ∀ᵐ x ∂MeasureTheory.volume, u j (x+z j)=f j ‖x‖) ∧
    let A := fun j => ∫ x : X, |u j x|^2;
    let B := fun j => ∫ x : X, |u j x|^4;
    let c := fun j => (A j/B j)^((1:ℝ)/2);
    let ℓ := fun j => ((c j)^2*A j)^(1/(N : ℝ));
    let ρ := fun (j : ℕ) (r : ℝ) => (c j*f j (ℓ j*r))^((4:ℝ)/3);
    (∀ᶠ j in Filter.atTop, 0 < R j ∧ ∀ r : ℝ, 0 ≤ r → (ρ j r=1/4 ↔ r=R j)) ∧ tend R R₀ ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 →
    (∀ᶠ j in Filter.atTop, ∀ t ∈ K, 0 < R j-Real.exp (-t/α j)) ∧
    TendstoUniformlyOn (fun j t => ρ j (R j-Real.exp (-t/α j))) pin Filter.atTop K ∧
    TendstoUniformlyOn (fun j t => ρ j (R j+Real.exp (-t/α j))) pout Filter.atTop K) := by
  exact TF47.entry TF47.finish
