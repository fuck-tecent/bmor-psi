import Conjectures.Tfc.Tf029.CriticalProfileAttainment

theorem Conjectures.Tfc.Tf029 : (by
    classical
    exact
    ∀ N : ℕ, 1≤N →
    let X := EuclideanSpace ℝ (Fin N);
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
    let rearrRel := fun (u v:X→ℝ) => AEMeasurable u MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ t:ℝ, 0<t → MeasureTheory.volume {x | t<u x} < ⊤) ∧ AEMeasurable v MeasureTheory.volume ∧
      (∀ x,0≤v x) ∧ (∃ f:ℝ→ℝ, AntitoneOn f (Set.Ioi 0) ∧ (∀ r:ℝ,0<r → 0≤f r) ∧
        ∀ x:X, x≠0 → v x=f ‖x‖) ∧
      (∀ t:ℝ,0<t → MeasureTheory.volume {x | t<v x}=MeasureTheory.volume {x | t<u x});
    let rearr := fun u:X→ℝ =>
      if h : ∃ v:X→ℝ, rearrRel u v then Classical.choose h else 0;
    let normed := fun (q:ℝ) (u:X→ℝ) (x:X) =>
      let v := rearr u;
      let a : ℝ := ∫ y:X, |v y|^(2:ℕ);
      let b : ℝ := ∫ y:X, |v y|^q;
      let c := (a/b)^(q-2)⁻¹;
      let r := (c^(2:ℕ)*a)^((N:ℝ)⁻¹);
      c*v ((r⁻¹)⁻¹ • x);
    let center := fun rho:X→ℝ => ∃ f:ℝ→ℝ, AntitoneOn f (Set.Ioi 0) ∧
      (∀ r:ℝ, 0<r → 0≤f r) ∧ rho =ᵐ[MeasureTheory.volume] (fun x => if x=0 then 0 else f ‖x‖);
    let strong := fun (s:ENNReal) (u:ℕ→X→ℝ) (v:X→ℝ) =>
      Filter.Tendsto (fun i => MeasureTheory.eLpNorm (u i-v) s MeasureTheory.volume) Filter.atTop (nhds 0);
    let n : ℝ := N;
    let cls := fun (m:ℝ) (rho:X→ℝ) => (∀ᵐ x ∂MeasureTheory.volume, 0≤rho x) ∧ MeasureTheory.MemLp rho (ENNReal.ofReal m) MeasureTheory.volume ∧
      MeasureTheory.MemLp rho 2 MeasureTheory.volume ∧ (∫ x:X, |rho x|^m)=1 ∧ (∫ x:X, |rho x|^(2:ℕ))=1;
    let sphere := 2*Real.pi^(n/2)/Real.Gamma (n/2);
    let coeff := deriv (fun a:ℝ => Real.Gamma ((n-a)/2) /
      (Real.Gamma (n/2)*(2:ℝ)^a*Real.Gamma (1+a/2))) 0;
    let nearK := (Metric.ball (0:X) 1).indicator (fun z:X => ‖z‖^((0:ℝ)-n));
    let farK := (Metric.ball (0:X) 1)ᶜ.indicator (fun z:X => ‖z‖^((0:ℝ)-n));
    let nearF := fun (rho:X→ℝ) (z:X) =>
      nearK z * (∫ x:X, |rho x-rho (x-z)|^(2:ℕ));
    let farF := fun (rho:X→ℝ) (z:X) => farK z * (∫ x:X, rho x*rho (x-z));
    let val := fun rho:X→ℝ => if MeasureTheory.Integrable (nearF rho) MeasureTheory.volume then
      ((coeff*(∫ x:X, |rho x|^(2:ℕ)) - (∫ z:X, nearF rho z)/(2*sphere) +
        (∫ z:X, farF rho z)/sphere : ℝ) : WithBot ℝ) else ⊥;
    let supv := fun m:ℝ => sSup {j:WithBot ℝ | ∃ rho:X→ℝ, cls m rho ∧ val rho=j};
    let maxer := fun (m:ℝ) (rho:X→ℝ) => cls m rho ∧ MeasureTheory.Integrable (nearF rho) MeasureTheory.volume ∧
      ∀ f:X→ℝ, cls m f → val f≤val rho;
    let ball := (Metric.ball (0:X) ((1/(MeasureTheory.volume : MeasureTheory.Measure X).real (Metric.ball (0:X) 1))^n⁻¹)).indicator (fun _ => (1:ℝ));
    ∀ p:ℝ, 1<p →
    (∀ α:ℝ, 0<α → α<n → α<n*(p-1) → ∃ u:X→ℝ, G α p (2*p) u) ∧
    (∃ J:ℝ, supv (2/p)=(J:WithBot ℝ) ∧ ∃ rho:X→ℝ,
      center rho ∧ maxer (2/p) rho ∧ val rho=(J:WithBot ℝ)) ∧
    (∃ J:ℝ, supv (2/p)=(J:WithBot ℝ) ∧ ∃ rho:X→ℝ,
      center rho ∧ maxer (2/p) rho ∧ val rho=(J:WithBot ℝ) ∧ ¬rho =ᵐ[MeasureTheory.volume] ball) ∧
    (∀ (α:ℕ→ℝ) (u:ℕ→X→ℝ), (∀ i, 0<α i ∧ α i < min n (n*(p-1))) →
      Filter.Tendsto α Filter.atTop (nhds 0) → (∀ i, G (α i) p (2*p) (u i)) →
      ∃ σ:ℕ→ℕ, StrictMono σ ∧ ∃ rho:X→ℝ, center rho ∧ maxer (2/p) rho ∧
      let roots := fun i => normed (2*p) (u (σ i));
      let dens := fun i x => |roots i x|^p;
      let rt := fun x => |rho x|^(1/p);
      Filter.Tendsto (fun i => ∫ x:X, |dens i x-rho x|^(2/p)) Filter.atTop (nhds 0) ∧
      strong 2 dens rho ∧ strong 2 roots rt ∧ strong (ENNReal.ofReal (2*p)) roots rt ∧
      ¬rho =ᵐ[MeasureTheory.volume] ball)) := by
  classical
  intro N hN X G rearrRel rearr normed center strong n cls sphere coeff nearK farK nearF farF val supv maxer ball p hp
  have hrel : rearrRel = fun u v => TfcTf000.OriginalRearrangement.IsSymmetricDecreasingRearrangement u v := by
    funext u v
    apply propext
    constructor <;> rintro ⟨a, b, c, d, e, f, g⟩ <;> exact ⟨a, b, c, d, e, f, g⟩
  have hrearr : rearr = TfcTf000.OriginalRearrangement.schwarzRearrangement (N := N) := by
    funext u
    dsimp only [rearr]
    rw [hrel]
    rfl
  have hnorm : normed (2 * p) = fun u => TfcTf000.CriticalProfile.centeredNormalizedRoot N p 0 u := by
    funext u x
    dsimp only [normed]
    rw [hrearr]
    rfl
  have hcls : cls = TfcTf000.CriticalProfile.DensityClass N := by
    funext m rho
    apply propext
    constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨a, b, c, d, e⟩
  have hval : val = TfcTf000.CriticalProfile.extendedEnergy (N := N) := rfl
  have hsup : supv = TfcTf000.CriticalProfile.variationalSupremum N := by
    dsimp only [supv]
    rw [hcls, hval]
    rfl
  have hmax : maxer = TfcTf000.CriticalProfile.IsGlobalMaximizer N := by
    dsimp only [maxer]
    rw [hcls, hval]
    rfl
  rw [hsup, hmax, hval, hnorm]
  refine ⟨?_, TfcTf000.CriticalProfile.critical_supremum_finite_attained hN hp,
    TfcTf000.CriticalProfile.critical_supremum_finite_attained_nonball hN hp, ?_⟩
  · intro α ha haN hap
    exact TfcTf000.CriticalProfile.original_critical_ground_exists hN hp ha haN hap
  · intro α u hadom ha hu
    exact TfcTf000.CriticalProfile.every_original_ground_sequence_critical_profile hN hp hadom ha hu
