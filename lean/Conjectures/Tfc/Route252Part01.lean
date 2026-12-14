import Conjectures.Tfc.Route252Part01.TrialAndSpectrum

set_option maxHeartbeats 400000 in
theorem Conjectures.Tfc.Route252Part01 :
  by
    classical
    exact
    let N : ℕ := 3; let α : ℝ := 1; let p : ℝ := 3/2; let q : ℝ := 4;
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
    let I := Set.Icc (-1 : ℝ) 1;
    let Field := ContinuousMap I ℝ;
    let μ := ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2/Real.pi)*Real.sqrt (1-(t.val)^2)));
    let v := fun t : I => (1+t.val)/2;
    let U := fun (l : ℕ) (t : I) => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val;
    let cf := fun (W : I → ℝ) (l : ℕ) => ∫ t, W t*U l t ∂μ;
    let w := Function.invFun (fun s : ℝ => s+s^5);
    let src := fun (t : I) (s : ℝ) =>
      let z := v t*s;
      let b := if v t = 1 then 3 else min 3 ((12/25)*v t/(1-v t));
      let c := max (-b) (min b z);
      let y := w c;
      if v t = 0 then 0 else 5/(v t)^2*(y^3+3*y^2/(1+5*y^4)*(z-c));
    let ns := fun (W : Field) t => src t (W t);
    let graph := fun (k : ℕ) (c : Fin k → ℝ) (W : Field) =>
      (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j:ℝ)+1)*cf W j = cf (ns W) j);
    let field := fun (k : ℕ) (c : Fin k → ℝ) => Classical.epsilon (graph k c);
    let residual := fun (k : ℕ) (c : Fin k → ℝ) (i : Fin k) =>
      cf (ns (field k c)) i/((i:ℝ)+1)-c i;
    let vf := fun x : X => (1+‖x‖^2/100)⁻¹;
    let tp := fun x : X => (⟨max (-1) (min 1 (2*vf x-1)), by
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : I);
    let embed := fun (u : X → ℝ) (W : Field) =>
      ∀ᵐ x ∂MeasureTheory.volume, potential u x = vf x * W (tp x);
    let cap : ℝ := 277719101830822407068413473217364339758390514616179200088 / (2:ℝ)^192;
    let k := (467/128 : ℝ);
    ∀ u : X → ℝ, ground u → dec 0 u →
      ∃ W : Field, embed u W ∧
        let x := cf W; let s := fun l : ℕ => ((l : ℝ)+1)*(x l)^2;
        Summable s ∧ Summable (fun l : ℕ => ((l : ℝ)+1)^2*(x l)^2) ∧
        D u = 50*Real.pi^2*(∑' l : ℕ, s l) ∧ D u = 9*E u ∧
        (∑' l : ℕ, s l) ≤ 45*cap/7 ∧
        (∑' l : ℕ, (((l : ℝ)+1)-k)*s l) < 0 ∧
        ∀ j : ℕ, j = 3 ∨ j = 7 →
          let M := ∑ i ∈ Finset.range j, (k-((i:ℝ)+1))*s i;
          0 < M ∧ (∑' l : ℕ, s (l+j)) < M/((j:ℝ)+1-k) ∧
            (∑' l : ℕ, ((l+j:ℕ)+1 : ℝ)*s (l+j)) < ((j:ℝ)+1)*M/((j:ℝ)+1-k) := by
  exact Route252Helpers.route252_part01_main
