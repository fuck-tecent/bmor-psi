import Conjectures.Tfc.Tf028.CriticalLogClassifier
import Conjectures.Tfc.Tf028.CriticalLogGroundExistence

theorem Conjectures.Tfc.Tf028 : (by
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
    let cls := fun (beta:ℝ) (rho:X→ℝ) => (∀ᵐ x ∂MeasureTheory.volume, 0≤rho x) ∧ MeasureTheory.MemLp rho 1 MeasureTheory.volume ∧
      MeasureTheory.MemLp rho (ENNReal.ofReal beta) MeasureTheory.volume ∧ (∫ x:X, rho x)=1 ∧ (∫ x:X, |rho x|^beta)=1;
    let nearK := (Metric.ball (0:X) 1).indicator (fun z:X => -Real.log ‖z‖);
    let farK := (Metric.ball (0:X) 1)ᶜ.indicator (fun z:X => Real.log ‖z‖);
    let prodV := (MeasureTheory.volume : MeasureTheory.Measure X).prod (MeasureTheory.volume : MeasureTheory.Measure X);
    let far := fun rho:X→ℝ => ∫⁻ z : X × X,
      ENNReal.ofReal (rho z.1*farK (z.1-z.2)*rho z.2) ∂prodV;
    let val := fun rho:X→ℝ => if far rho≠⊤ then
      (((∫ z : X × X, rho z.1*nearK (z.1-z.2)*rho z.2 ∂prodV) - (far rho).toReal:ℝ):WithBot ℝ) else ⊥;
    let maxer := fun (beta:ℝ) (rho:X→ℝ) => cls beta rho ∧ far rho≠⊤ ∧
      ∀ f:X→ℝ, cls beta f → val f≤val rho;
    let pot := fun (rho:X→ℝ) (x:X) => ∫ y:X, (-Real.log ‖x-y‖)*rho y;
    let regular := fun (beta:ℝ) (rho:X→ℝ) => Continuous rho ∧ MeasureTheory.Integrable (fun x:X => Real.log (2+‖x‖)*rho x) MeasureTheory.volume ∧
      (∃ γ:ℝ, 0<γ ∧ γ < min 1 (1/(beta-1)) ∧ ∃ C:ℝ, 0≤C ∧
        ∀ x y:X, |rho x-rho y|≤C*‖x-y‖^γ) ∧ ContDiff ℝ 1 (pot rho) ∧
      (∃ R:ℝ, 0<R ∧ (∀ x:X, ‖x‖<R → 0<rho x) ∧
        (∀ x:X, R≤‖x‖ → rho x=0) ∧
        (∀ x y:X, ‖x‖<‖y‖ → ‖y‖<R → rho y<rho x) ∧
        (∃ l:ℝ, l<0 ∧ ∀ e:X, ‖e‖=1 → HasDerivAt (fun r:ℝ => pot rho (r • e)) l R) ∧
        (∃ d:ℝ, 0<d ∧ ∀ e:X, ‖e‖=1 → Filter.Tendsto
          (fun r:ℝ => rho (r • e)/(R-r)^(1/(beta-1))) (nhdsWithin R (Set.Iio R)) (nhds d)));
    (∀ beta:ℝ, 1<beta → ∀ a b:X→ℝ, maxer beta a → center a → maxer beta b → center b → a =ᵐ[MeasureTheory.volume] b) ∧
    (∀ q:ℝ, 2<q → ∃ rho:X→ℝ, maxer (q/2) rho ∧ center rho ∧ regular (q/2) rho ∧
      (∀ f:X→ℝ, maxer (q/2) f → center f → f =ᵐ[MeasureTheory.volume] rho) ∧
      ∀ (α:ℕ→ℝ) (u:ℕ→X→ℝ), (∀ i, 0<α i ∧ α i<(N:ℝ)) →
        Filter.Tendsto α Filter.atTop (nhds (N:ℝ)) → (∀ i, G (α i) 2 q (u i)) →
        let roots := fun i => normed q (u i);
        let dens := fun i x => |roots i x|^(2:ℝ);
        let rt := fun x => |rho x|^(1/(2:ℝ));
        strong 1 dens rho ∧ strong (ENNReal.ofReal (q/2)) dens rho ∧ strong 2 roots rt ∧
          strong (ENNReal.ofReal q) roots rt) ∧
    (∀ (beta ε:ℝ), 1<beta → 0<ε → ε*(beta/(beta-1))<(N:ℝ) →
      ∃ u:X→ℝ, G ((N:ℝ)-ε) 2 (2*beta) u) ∧
    (∀ q:ℝ, 2<q → ∃ δ:ℝ, 0<δ ∧ δ<(N:ℝ) ∧ ∀ α:ℝ, (N:ℝ)-δ<α → α<(N:ℝ) →
      ∃ u:X→ℝ, G α 2 q u)) := by
  classical
  intro N hN X G rearrRel rearr normed center strong cls nearK farK prodV far val maxer pot regular
  have hrel : rearrRel = fun u v => TfcTf000.OriginalRearrangement.IsSymmetricDecreasingRearrangement u v := by
    funext u v
    apply propext
    constructor <;> rintro ⟨a, b, c, d, e, f, g⟩ <;> exact ⟨a, b, c, d, e, f, g⟩
  have hrearr : rearr = TfcTf000.OriginalRearrangement.schwarzRearrangement (N := N) := by
    funext u
    dsimp only [rearr]
    rw [hrel]
    rfl
  have hnorm : normed = fun q u => TfcTf000.CriticalLog.normalizedRoot N q 0 u := by
    funext q u x
    dsimp only [normed]
    rw [hrearr]
    rfl
  have hcls : cls = TfcTf000.CriticalLog.DensityClass N := by
    funext m rho
    apply propext
    constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨a, b, c, d, e⟩
  have hfar : far = TfcTf000.CriticalLog.extendedFarEnergy (N := N) := rfl
  have hval : val = TfcTf000.CriticalLog.extendedEnergy (N := N) := by
    funext rho
    dsimp only [val]
    rw [hfar]
    unfold TfcTf000.CriticalLog.extendedEnergy TfcTf000.CriticalLog.FiniteFarEnergy
    split <;> rfl
  have hmax : maxer = TfcTf000.CriticalLog.IsGlobalMaximizer N := by
    dsimp only [maxer]
    rw [hcls, hval]
    rfl
  have hregular : regular = TfcTf000.CriticalLog.RegularRadialData N := by
    funext m rho
    apply propext
    constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨a, b, c, d, e⟩
  rw [hmax, hregular, hnorm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β hβ u v hu hcu hv hcv
    exact TfcTf000.CriticalLog.IsGlobalMaximizer.centered_log_eq_ae hN hβ hu hcu hv hcv
  · intro q hq
    exact TfcTf000.CriticalLog.exists_unique_centered_log_profile_whole_limit hN hq
  · intro β ε hβ hε h
    exact TfcTf000.CriticalLog.original_ground_exists hN hβ hε h
  · intro q hq
    exact TfcTf000.CriticalLog.eventual_original_ground_exists hN hq
