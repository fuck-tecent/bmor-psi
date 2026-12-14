import Conjectures.Tfc.Tf010.Pgt2NearNewtonOriginalUniqueness

theorem Conjectures.Tfc.Tf010 : (by
    classical
    exact
    ∀ (N:ℕ) (p q:ℝ), 3≤N → 2<p → 2*(N:ℝ)*p/((N:ℝ)+2)<q →
    let X := EuclideanSpace ℝ (Fin N);
    let admiss := fun α:ℝ => 1≤N ∧ 0<α ∧ α<(N:ℝ) ∧ ((N:ℝ)+α)/(N:ℝ)<p ∧ 2*(N:ℝ)*p/((N:ℝ)+α)<q;
    let G : ℝ → ℝ → ℝ → (X→ℝ) → Prop := fun α p q =>
      let X := EuclideanSpace ℝ (Fin N);
      let n : ℝ := N;
      let adm := 1 ≤ N ∧ 0 < α ∧ α < n ∧ (n+α)/n < p ∧ 2*n*p/(n+α) < q;
      let k := fun z : X => if z=0 then 0 else Real.Gamma ((n-α)/2) /
        (Real.pi^(n/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-n);
      let V := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
      let A := fun u : X → ℝ => ∫ x : X, |u x|^(2 : ℕ);
      let B := fun u : X → ℝ => ∫ x : X, |u x|^q;
      let D := fun u : X → ℝ => ∫ x : X, V u x*|u x|^p;
      let E := fun u => A u/2 + B u/q - D u/(2*p);
      let P := fun u => n*A u/2 + n*B u/q - (n+α)*D u/(2*p);
      let space := fun u : X → ℝ => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume;
      let nz := fun u : X → ℝ => ¬ u =ᵐ[MeasureTheory.volume] 0;
      let sol := fun u : X → ℝ => space u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧ nz u ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x+(u x)^(q-1)=V u x*(u x)^(p-1));
      let feasible := fun u : X → ℝ => space u ∧ nz u ∧ P u=0;
      let ground := fun u : X → ℝ => adm ∧ sol u ∧ feasible u ∧ ∀ w, feasible w → E u ≤ E w;
      ground;
    let witness := fun (u:X→ℝ) (f:ℝ→ℝ) => AntitoneOn f (Set.Ioi 0) ∧
      (∀ r:ℝ, 0<r → 0≤f r) ∧ u =ᵐ[MeasureTheory.volume] (fun x => f ‖x‖);
    let rad := fun f:ℝ→ℝ => sSup {r:ℝ | 0<r ∧ 0<f r};
    (∃ δ:ℝ, 0<δ ∧ (∀ α:ℝ, |α-2|<δ → admiss α) ∧ ∀ α:ℝ, |α-2|<δ →
      ∀ u v:X→ℝ, G α p q u → G α p q v → ∀ f g:ℝ→ℝ, witness u f → witness v g →
      rad f=rad g ∧ u =ᵐ[MeasureTheory.volume] v) ∧
    (∃ δ:ℝ, 0<δ ∧ (∀ α:ℝ, |α-2|<δ → admiss α) ∧ ∀ α:ℝ, |α-2|<δ →
      ∀ u v:X→ℝ, G α p q u → G α p q v → ∃ a:X, u =ᵐ[MeasureTheory.volume] (fun x => v (x-a)))) := by
  classical
  intro N p q hN hp hq X admiss G witness rad
  constructor
  · obtain ⟨δ, hδ, had, h⟩ :=
      TfcTf000.Pgt2NearNewtonOriginalUniqueness.original_ground_radial_uniqueness_near_two hN hp hq
    refine ⟨δ, hδ, had, ?_⟩
    intro α hα u v hu hv f g hf hg
    exact h α hα u v hu hv ⟨f, hf.1, hf.2.1, hf.2.2⟩ ⟨g, hg.1, hg.2.1, hg.2.2⟩
  · exact TfcTf000.Pgt2NearNewtonOriginalUniqueness.original_ground_translation_uniqueness_near_two hN hp hq
