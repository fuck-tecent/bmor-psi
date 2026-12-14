import Conjectures.Tfc.Tf072.Payment

set_option maxHeartbeats 800000 in
theorem Conjectures.Tfc.Tf072 : (by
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
    let N : ℕ := 3; let α : ℝ := 1; let p : ℝ := 3/2; let X := EuclideanSpace ℝ (Fin N);
    let k := fun z : X => if z=0 then 0 else Real.Gamma (((N : ℝ)-α)/2) /
      (Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-(N : ℝ));
    let pot := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun (u : X → ℝ) => ∫ x : X, |u x|^2;
    let D := fun (u : X → ℝ) => ∫ x : X, pot u x*|u x|^p;
    let feasible := fun (u : X → ℝ) => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, |u x| ≤ 1) ∧
      ¬(u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ (N : ℝ)*A u/2-((N : ℝ)+α)*D u/(2*p)=0;
    let capMin := fun (u : X → ℝ) => feasible u ∧ ∀ w, feasible w →
      A u/2-D u/(2*p) ≤ A w/2-D w/(2*p);
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let cap := fun (u : X → ℝ) =>
      capMin u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧ centered u ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x=min ((pot u x)^2) 1);
    let contact := fun (u : X → ℝ) (R : ℝ) => 0 < R ∧ ∀ x : X,
      (‖x‖=R ↔ pot u x=1) ∧ (‖x‖<R ↔ 1<pot u x) ∧ (R<‖x‖ ↔ pot u x<1);
    let radial := fun (W : X → ℝ) => ∀ x y : X, ‖x‖=‖y‖ → W x=W y;
    let w := fun (r : ℝ) => (r-1)/r^3;
    let K := fun t s : ℝ => s/t*Real.log ((s+t)/|s-t|);
    (∀ u, cap u → (∃ R, contact u R) ∧ ∀ W, radial W → Continuous W →
      (∃ b : ℝ, ∀ x, |W x| ≤ b) →
      (∀ x, W x=∫ y : X, k (x-y)*(if pot u y<1 then 3*(pot u y)^2 else 0)*W y) → W=0) ∧
    (∀ u v, cap u → cap v → (u =ᵐ[MeasureTheory.volume] v) ∧
      ∀ (R₁ R₂ : ℝ) (e : X), contact u R₁ → contact v R₂ → ‖e‖=1 →
      let h₁ := fun t : ℝ => pot u ((R₁*t) • e); let h₂ := fun t : ℝ => pot v ((R₂*t) • e);
      ∀ t : ℝ, 1 < t → (R₂/Real.pi)/w t * (∫ s in Set.Ioi (1 : ℝ),
        |K t s-h₁ t*K 1 s| * ((h₁ s)^2+h₁ s*h₂ s+(h₂ s)^2)*w s) ≤ 1589/1600) ∧
    (∃ Q : ℝ, ∀ q : ℝ, 9/4 < q → Q ≤ q → ∀ u v, target 3 1 (3/2) q u → target 3 1 (3/2) q v →
      ∃ z : X, ∀ᵐ x ∂MeasureTheory.volume, u x=v (x-z))) := by
  exact Scout072.Cert.solved_072
