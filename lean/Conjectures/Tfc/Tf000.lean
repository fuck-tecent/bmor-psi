import Conjectures.Tfc.Tf000.OriginalRearrangement

open MeasureTheory
open scoped ENNReal

theorem Conjectures.Tfc.Tf000 : (by
    classical
    exact
    ∀ (N:ℕ) (α p q:ℝ),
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
    let equiv := fun u v : X → ℝ => ∃ a : X, u =ᵐ[MeasureTheory.volume] (fun x => v (x-a));
    let rearrRel := fun (u v:X→ℝ) => AEMeasurable u MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ t:ℝ, 0<t → MeasureTheory.volume {x | t<u x} < ⊤) ∧ AEMeasurable v MeasureTheory.volume ∧
      (∀ x,0≤v x) ∧ (∃ f:ℝ→ℝ, AntitoneOn f (Set.Ioi 0) ∧ (∀ r:ℝ,0<r → 0≤f r) ∧
        ∀ x:X, x≠0 → v x=f ‖x‖) ∧
      (∀ t:ℝ,0<t → MeasureTheory.volume {x | t<v x}=MeasureTheory.volume {x | t<u x});
    let rearr := fun u:X→ℝ =>
      if h : ∃ v:X→ℝ, rearrRel u v then Classical.choose h else 0;
    let minim := fun u:X→ℝ => adm ∧ (∀ᵐ x ∂MeasureTheory.volume, 0≤u x) ∧ feasible u ∧
      ∀ v, feasible v → E u ≤ E v;
    ∀ u:X→ℝ, minim u → ∃ a:X, u =ᵐ[MeasureTheory.volume] (fun x => rearr u (x-a)) ∧
      rearrRel u (rearr u) ∧ minim (rearr u)) := by
  classical
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv rearrRel rearr minim u hu
  let params : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hA (j : X → ℝ) : TfcTf000.massL2 j = A j := by
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    rfl
  have hP (j : X → ℝ) : TfcTf000.pohozaev params j = P j := by
    unfold TfcTf000.pohozaev
    rw [hA]
    rfl
  have hE (j : X → ℝ) : TfcTf000.energy params j = E j := by
    unfold TfcTf000.energy TfcTf000.localEnergy
    rw [hA]
    rfl
  have hfeasible (j : X → ℝ) : TfcTf000.IsPohozaevCompetitor params j ↔ feasible j := by
    unfold TfcTf000.IsPohozaevCompetitor
    rw [hP]
    rfl
  have hminim (j : X → ℝ) : TfcTf000.FullP.Minimizer params j ↔ minim j := by
    constructor
    · intro h
      refine ⟨h.parameters, h.nonnegative, (hfeasible j).mp h.competitor, fun w hw => ?_⟩
      simpa only [hE] using h.minimizes w ((hfeasible w).mpr hw)
    · rintro ⟨hadm, hnonneg, hfeas, hleast⟩
      refine ⟨hadm, hnonneg, (hfeasible j).mpr hfeas, fun w hw => ?_⟩
      simpa only [hE] using hleast w ((hfeasible w).mp hw)
  have hrel (j : X → ℝ) : TfcTf000.OriginalRearrangement.IsSymmetricDecreasingRearrangement u j ↔
      rearrRel u j := by
    constructor
    · rintro ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
      exact ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
    · rintro ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
      exact ⟨huM, hu₀, hfinite, hjM, hj₀, hrad, hmeasure⟩
  let v := TfcTf000.OriginalRearrangement.schwarzRearrangement u
  obtain ⟨a, haut, hvrel, hvmin⟩ :=
    TfcTf000.OriginalRearrangement.fullP_minimizer_is_translate_of_rearrangement ((hminim u).mpr hu)
  have hex : ∃ j : X → ℝ, rearrRel u j := ⟨v, (hrel v).mp hvrel⟩
  have hr : rearrRel u (rearr u) := by
    change rearrRel u (if h : ∃ j, rearrRel u j then Classical.choose h else 0)
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hae : v =ᵐ[TfcTf000.lebesgue N] rearr u :=
    hvrel.unique_ae hu.1.1 ((hrel (rearr u)).mpr hr)
  exact ⟨a, haut.trans (TfcTf000.translate_ae_eq a hae), hr,
    (hminim (rearr u)).mp (hvmin.congr_ae hae)⟩
