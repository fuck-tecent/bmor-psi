import Conjectures.Tfc.Tf039.TF039WholeSequenceOriginalConsumer20261016
import Conjectures.Tfc.Tf039.CriticalProfileGroundExistence

theorem Conjectures.Tfc.Tf039 : (by
    classical
    exact
    ∀ N:ℕ, 1≤N →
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
    let strong := fun (s:ENNReal) (u:ℕ→X→ℝ) (v:X→ℝ) =>
      Filter.Tendsto (fun i => MeasureTheory.eLpNorm (u i-v) s MeasureTheory.volume) Filter.atTop (nhds 0);
    let n : ℝ := N;
    let cls := fun rho:X→ℝ => (∀ᵐ x ∂MeasureTheory.volume, 0≤rho x) ∧ MeasureTheory.MemLp rho 1 MeasureTheory.volume ∧ MeasureTheory.MemLp rho 2 MeasureTheory.volume ∧
    (∫ x:X, rho x)=1 ∧ (∫ x:X, |rho x|^(2:ℕ))=1;
    let weak := fun u:X→ℝ => ∃ f:ℝ→ℝ, AntitoneOn f (Set.Ioi 0) ∧ (∀ r:ℝ, 0<r → 0≤f r) ∧
    u =ᵐ[MeasureTheory.volume] (fun x => f ‖x‖);
    let center := fun rho:X→ℝ => ∃ f:ℝ→ℝ, AntitoneOn f (Set.Ioi 0) ∧
      (∀ r:ℝ, 0<r → 0≤f r) ∧ rho =ᵐ[MeasureTheory.volume] (fun x => if x=0 then 0 else f ‖x‖);
    let sphere := 2*Real.pi^(n/2)/Real.Gamma (n/2);
    let dg := fun s:ℝ => deriv Real.Gamma s/Real.Gamma s;
    let κ := -(dg (n/2)+dg 1)/2 - Real.log 2;
    let nearK := (Metric.ball (0:X) 1).indicator (fun z:X => ‖z‖^((0:ℝ)-n));
    let farK := (Metric.ball (0:X) 1)ᶜ.indicator (fun z:X => ‖z‖^((0:ℝ)-n));
    let near := fun rho:X→ℝ => ∫⁻ z:X, ENNReal.ofReal
      (nearK z*(∫ x:X, |rho x-rho (x-z)|^(2:ℕ)));
    let far := fun rho:X→ℝ => ∫ z:X, farK z*(∫ x:X, rho x*rho (x-z));
    let val := fun rho:X→ℝ => if near rho=⊤ then (⊥ : WithBot ℝ) else
      ((κ*(∫ x:X, |rho x|^(2:ℕ)) - (near rho).toReal/(2*sphere) + far rho/sphere:ℝ):WithBot ℝ);
    let best := sSup {r:ℝ | ∃ rho:X→ℝ, cls rho ∧ val rho=(r:WithBot ℝ)};
    let root := fun (u:X→ℝ) (a x:X) =>
      let A : ℝ := ∫ y:X, |u y|^(2:ℕ);
      let B : ℝ := ∫ y:X, |u y|^(4:ℝ);
      let c := (A/B)^((4:ℝ)-2)⁻¹;
      let r := (c^(2:ℕ)*A)^n⁻¹;
      c*u (a+r • x);
    (∃ rho:X→ℝ, center rho ∧ cls rho ∧ val rho=(best:WithBot ℝ) ∧
      (∀ f:X→ℝ, center f → cls f → val f=(best:WithBot ℝ) → f =ᵐ[MeasureTheory.volume] rho) ∧
      ∀ (α:ℕ→ℝ) (u:ℕ→X→ℝ) (a:ℕ→X), (∀ i, 0<α i ∧ α i<n) →
        Filter.Tendsto α Filter.atTop (nhds 0) → (∀ i, G (α i) 2 4 (u i)) →
        (∀ i, weak (fun x => u i (x-(-a i)))) →
        let roots := fun i => root (u i) (a i);
        let dens := fun i x => (roots i x)^(2:ℕ);
        let rt := fun x => |rho x|^(1/(2:ℝ));
        Filter.Tendsto (fun i => ∫ x:X, |dens i x-rho x|^(1:ℝ)) Filter.atTop (nhds 0) ∧
        strong 2 dens rho ∧ strong 2 roots rt ∧ strong 4 roots rt) ∧
    (∀ α:ℝ, 0<α → α<n → ∃ u:X→ℝ, G α 2 4 u) ∧
    (∀ (α:ℝ) (u:X→ℝ), G α 2 4 u → ∃ a:X, weak (fun x => u (x-(-a))))) := by
  classical
  intro N hN X G strong n cls weak center sphere dg κ nearK farK near far val best root
  have hcls : cls = TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013.FullUnitDensity (N := N) := by
    funext rho
    apply propext
    constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨a, b, c, d, e⟩
  have hw : weak = fun u => Nonempty (TfcTf000.RadialBoundary.WeakRadialWitness u) := by
    funext u
    apply propext
    constructor
    · rintro ⟨f, hanti, hnn, heq⟩
      exact ⟨⟨f, hanti, hnn, heq⟩⟩
    · rintro ⟨⟨f, hanti, hnn, heq⟩⟩
      exact ⟨f, hanti, hnn, heq⟩
  have hval : val = TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013.fullFinitePart (N := N) := rfl
  have hbest : best = TfcTf000.CriticalAlphaZeroFullM1FinitePart20261013.fullSupremum N := by
    dsimp only [best]
    rw [hcls, hval]
    rfl
  rw [hbest, hcls, hval, hw]
  refine ⟨TfcTf000.TF039WholeSequenceOriginalConsumer20261016.original_all_choice_whole_sequence_exact_consumer hN, ?_, ?_⟩
  · intro α ha haN
    have h := TfcTf000.CriticalProfile.original_critical_ground_exists hN (p := 2)
      (by norm_num) ha haN (by norm_num; exact haN)
    change ∃ u : X → ℝ, G α 2 (2 * 2) u at h
    rw [show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  · intro α u hu
    exact TfcTf000.TF039LegitimateCenter20261016.legitimate_centers_exist hu
