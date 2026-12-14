import Conjectures.Tfc.Route251.Part4Ground

theorem Conjectures.Tfc.Route251 : (by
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
    (∀ (t : I) (s : ℝ), DifferentiableAt ℝ (src t) s ∧ 0 ≤ deriv (src t) s ∧
      deriv (src t) s < 17/3) ∧
    (∃ (t : I) (s : ℝ), 5 < deriv (src t) s) ∧
    (∀ c : Fin 5 → ℝ, ∃! W : Field, graph 5 c W) ∧
    (ContDiff ℝ 1 (residual 5)) ∧
    (∀ u : X → ℝ, ground u → dec 0 u → ∃ c : Fin 5 → ℝ,
      residual 5 c = 0 ∧ embed u (field 5 c)) ∧
    (∀ (u j : X → ℝ) (c : Fin 5 → ℝ), ground u → ground j → dec 0 u → dec 0 j →
      embed u (field 5 c) → embed j (field 5 c) → u =ᵐ[MeasureTheory.volume] j)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TfcRoute251.conjunct1
  · exact TfcRoute251.conjunct2
  · exact TfcRoute251.conjunct3
  · exact TfcRoute251.conjunct4
  · intro u hu hdec
    have h4 : (3 : ℝ) + 1 = 4 := by norm_num
    have h3 : (2 : ℝ) * (3 / 2) = 3 := by norm_num
    have hu' : TfcRoute251.groundFun u := by
      simpa only [TfcRoute251.groundFun, TfcRoute251.admissibleFun, TfcRoute251.PFun,
        TfcRoute251.EFun, TfcRoute251.CFun, TfcRoute251.DFun, TfcRoute251.potentialFun,
        TfcRoute251.KFun, Nat.cast_ofNat, h4, h3] using hu
    obtain ⟨c, hres, hemb⟩ := TfcRoute251.conjunct5 u hu' hdec
    refine ⟨c, hres, ?_⟩
    simp only [Nat.cast_ofNat]
    exact hemb
  · intro u j c hu hj _ _ heu hej
    have h4 : (3 : ℝ) + 1 = 4 := by norm_num
    have h3 : (2 : ℝ) * (3 / 2) = 3 := by norm_num
    have hu' : TfcRoute251.groundFun u := by
      simpa only [TfcRoute251.groundFun, TfcRoute251.admissibleFun, TfcRoute251.PFun,
        TfcRoute251.EFun, TfcRoute251.CFun, TfcRoute251.DFun, TfcRoute251.potentialFun,
        TfcRoute251.KFun, Nat.cast_ofNat, h4, h3] using hu
    have hj' : TfcRoute251.groundFun j := by
      simpa only [TfcRoute251.groundFun, TfcRoute251.admissibleFun, TfcRoute251.PFun,
        TfcRoute251.EFun, TfcRoute251.CFun, TfcRoute251.DFun, TfcRoute251.potentialFun,
        TfcRoute251.KFun, Nat.cast_ofNat, h4, h3] using hj
    have heu' : TfcRoute251.embedFun u (TfcRoute251.field 5 c) := by
      simp only [Nat.cast_ofNat] at heu; exact heu
    have hej' : TfcRoute251.embedFun j (TfcRoute251.field 5 c) := by
      simp only [Nat.cast_ofNat] at hej; exact hej
    exact TfcRoute251.conjunct6 u j hu' hj' ⟨c, heu', hej'⟩
